module

public import PU2.OneDUndecidableIntervals

@[expose] public section


/-!
# Upper bound on finite survival

After alignment, consume single ready blocks or whole working pairs.
When fewer than two blocks remain stop immediately. This gives at most
127 discarded sites on each end, with no assumptions on the truncated
computations or on their boundary symbols.
-/
namespace PU2.Sim
open Register

def combine (a b : Board) : Tape := fun p => if p.1 then b p.2 else a p.2

lemma combine_fits {a b : Board} {N : ℕ} (ha : a.Fits N) (hb : b.Fits N) :
    (combine a b).Bounded N := by
  rintro ⟨_|_,i⟩
  · exact ha i
  exact hb i

lemma Homes.multiple {N : ℕ} {w : Word} (h : Homes N w) : ∃ n, w.length = 64*n := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | cons _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by simp [hn,Nat.mul_add,Nat.add_comm]⟩

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language} {w : Word} {n : ℕ}

namespace Stable

variable (h : Stable M E B S) (hv : Valid E B)
include h hv

lemma settle {t : Tape} {c : Control} (ht : t.Bounded E.N) (hc : c.Bounded E.N)
    (p : Pos) (hw : S (inFlight c t p)) :
    ∃ q, Homes E.N q ∧ q.length = 128 ∧ S q := by
  obtain ⟨u,hu,hs⟩ := h.normalize hv ht hc hw
  have a : Track.Fits E.N (lane u false false) := (hu.half false).track
  have b : Track.Fits E.N (lane u true false) := (hu.half true).track
  exact ⟨_,Homes.two a b,by simp,(h.pair_canon hu).mp hs⟩

lemma consume (hw : S w) (hb : Begin w) (hl : 128 ≤ w.length) :
    ∃ p r : Word, Homes E.N p ∧ Begin r ∧ 0 < p.length ∧
      w.length = p.length+r.length ∧ S (p++r) := by
  obtain ⟨F,s,rfl⟩ := front w (by omega)
  simp only [List.length_append,block_length] at hl
  obtain ⟨G,r,rfl⟩ := front s (by omega)
  obtain ⟨hf,hp,hg,hj⟩ := h.doubleBlock hw hb
  have hG := (h.left (block F)).right r
  have hF := h.right (block G ++ r)
  have hR := h.right r
  have hw' : S ((block F ++ block G) ++ r) := by simpa using hw
  rcases hf.classify.entry hp with ⟨i,a,rfl⟩|⟨i,c,a,rfl⟩|⟨a,rfl⟩
  · have ha := (hF.mark_bounds hw).1
    have he : leave (mark .ready i rest a) = .post := leave_mark _ _ _ _
    have hs := h.successor hw hf he
    exact ⟨_,_,Homes.one ha.track,hs,by simp,by simp,(hF.canonical ha i).mp hw⟩
  · rw [leave_mark] at hj
    obtain ⟨b,rfl⟩ := hg.classify.post (east_post hj)
    obtain ⟨ha,hc⟩ := hF.mark_bounds hw
    have ht := combine_fits ha (hG.flat_bounds hw)
    obtain ⟨q,hq,hql,hs⟩ := hR.settle hv ht hc (false,i) hw'
    have hr := (h.left _).successor hw hg rfl
    exact ⟨q,r,hq,hr,by omega,by simp [hql];omega,hs⟩
  · obtain ⟨i,c,b,rfl⟩ := hg.classify.west (pre_west hj)
    obtain ⟨hb,hc⟩ := hG.mark_bounds hw
    have ht := combine_fits (hF.flat_bounds hw) hb
    obtain ⟨q,hq,hql,hs⟩ := hR.settle hv ht hc (true,i) hw'
    have he : leave (mark (.work true) i c b) = .post := leave_mark _ _ _ _
    have hr := (h.left _).successor hw hg he
    exact ⟨q,r,hq,hr,by omega,by simp [hql];omega,hs⟩

lemma greedy (hw : S w) (hb : Begin w) :
    ∃ p r : Word, Homes E.N p ∧ r.length ≤ 127 ∧
      w.length = p.length+r.length ∧ S (p++r) := by
  induction w using WellFounded.induction (measure (fun a : Word => a.length)).wf generalizing S with
  | h w ih =>
  by_cases hl : 128 ≤ w.length
  · obtain ⟨p,r,hp,hr,hpos,he,hs⟩ := h.consume hv hw hb hl
    have hn : r.length < w.length := by omega
    obtain ⟨q,t,hq,ht,hlen,hst⟩ := ih r hn (h.left p) hs hr
    exact ⟨p++q,t,hp.append hq,ht,by rw [List.length_append];omega,
      by rw [List.append_assoc];exact hst⟩
  exact ⟨[],w,.nil,by omega,by simp,hw⟩


end Stable

/-- A word exceeding the expansion of n forces a parent word of length
at least n+1. No information about a halting time enters the parser. -/
theorem Live.ascend (hw : Live M E B n) (V : Verifier M B) (hv : Valid E B)
    {k : ℕ} (hl : 64*k + 254 < n) : Live M (E.up M) B (k+1) := by
  by_cases hk : k=0
  · subst k;exact Live.one _ _ _
  obtain ⟨S,h,w,rfl,hw⟩ := hw
  obtain ⟨l,w,rfl,ha,hb⟩ := h.align hw (by omega)
  obtain ⟨p,r,hp,hr,he,hs⟩ := (h.left l).greedy hv hw hb
  obtain ⟨a,ea⟩ := hp.multiple
  rw [List.length_append] at hl
  exact ((h.left l).right r).project_live V hv hp hs (by omega) (by omega)

theorem upper_step (V : Verifier M B) (hv : Valid E B) (h : ¬Live M (E.up M) B (n+1)) :
    ¬Live M E B (64*n+254+1) := fun hw => h (hw.ascend V hv (by omega))

end PU2.Sim
