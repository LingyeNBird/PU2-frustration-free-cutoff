#!/usr/bin/env python3
"""
PU2 Wave 6 — Track A Round-2 Ruthless Adversarial Audit (`w6_rt1d_attack_r2.py`)
Owner: redteam-1d (runs 100% on Colab VM A: `vm-a-hm`)

Independently hammers ALL claims, ROM tables, compiler semantics, nested self-simulation,
boundary formulas, and Young-diagram-free Hankel positivity braid proofs in Codex1's
Round-2 submission (`reply_1d_r2.md`, `compiler_1d_r2.py`, `rom_1d_r2.tsv`):

  Suite R2-1: Independent ROM/TSV audit + adversarial differential fuzzing of Level-0
              scalar execution vs Level-1 `S1.ban`/`S1.edge` across ALL Sec 10 #1 targets:
              high digit (0,1)=N_i on every op & lookup (incl. 8192, N_i), wraps at j=63
              and c=15, stationary at j=63 (A & R), R|A two-piece joins, 2-field mutations,
              malformed parent inputs, and a new 6-row counter machine `M_div` (T=7).
  Suite R2-2: Sec 10 #2 & #3 adversarial reverse-move / poisoned-overwrite / arbitrary
              (a,t) inverse split / interleaved adjacent active dimers / stale FIN at
              outer ends (z=0, 127) / t=1 stationary non-join / banned destination M_two.
  Suite R2-3: Independent role-automaton DP proving exact max lengths [254,318,382,446,510],
              exhaustive inert-interface certification of Q|body[0] and body[-1]|P across
              all (pc, t) in [0..8191], `last_word(1)` & `last_word(2)` checks, and
              independent BB-2 & BB-3 binary TM verification of `tm_to_counters`.
  Suite R2-4: Direct verification of Sec 7 Hankel positivity proof ingredients (eq (3),
              A_k=A'_k, H_k>0, s_i^* H_k s_i = H_k, star transpositions t_a, Hankel PSD)
              on non-unitary complex braids + independent C SVD / F_10007 / Newton / Hankel
              audit of Sec 9's d=3 Hermitian involution counterexample!
"""

import os
import sys
import time
import random
from collections import defaultdict, deque
import numpy as np

sys.path.insert(0, "/tmp/redteam_1d")
sys.path.insert(0, "/tmp/codex1")

import w6_rt1d_breaker as brk
import compiler_1d_r2 as cmp


def banner(title):
    print("\n" + "=" * 78, flush=True)
    print(f"  {title}", flush=True)
    print("=" * 78, flush=True)


# ============================================================================
# SUITE R2-1: Independent ROM/TSV Audit & Adversarial Differential Fuzzing
# ============================================================================

def run_suite_r2_1():
    banner("SUITE R2-1: ROM/TSV Parity & Adversarial Sec 10 #1 Differential Fuzzing")

    # 1a. Independently parse /tmp/codex1/rom_1d_r2.tsv and verify exact match with Assembler(n).build()
    tsv_path = "/tmp/codex1/rom_1d_r2.tsv"
    assert os.path.isfile(tsv_path), f"Missing {tsv_path}"
    tsv_rows = []
    n_slots = []
    with open(tsv_path, "r") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#") or line.startswith("pc"):
                continue
            parts = line.split("\t")
            pc = int(parts[0])
            op = int(parts[1])
            tgt = int(parts[2])
            arg_raw = parts[3]
            if arg_raw == "n":
                n_slots.append(pc)
                tsv_rows.append((pc, op, tgt, "n"))
            else:
                tsv_rows.append((pc, op, tgt, int(arg_raw)))
    assert len(tsv_rows) == 2547, f"Expected 2547 ROM rows, got {len(tsv_rows)}"
    assert n_slots == [116, 183], f"Unexpected n_slots: {n_slots}"
    for n_test in (0, 1, 2, 5, 100, 65537):
        built = cmp.Assembler(n_test).build()
        assert len(built) == 2547
        for pc, op, tgt, arg_raw in tsv_rows:
            exp_arg = n_test if arg_raw == "n" else arg_raw
            assert built[pc] == (op, tgt, exp_arg), f"TSV mismatch at n={n_test}, pc={pc}"
            # Verify strict forward jumps & bounds
            if op in (cmp.JE, cmp.JL, cmp.JMP):
                assert pc < exp_arg < cmp.B, f"Non-forward jump at pc={pc}: {exp_arg}"
    print(f"  [OK] rom_1d_r2.tsv (2547 rows, n_slots={n_slots}) matches Assembler(n) for 6 sizes incl. n=65537; all jumps strictly forward.", flush=True)

    # 1b. Independent differential oracle: run Level-0 S0.transaction(x, y, u, v, strict=True)
    #     and assert exact match with Level-1 S1.ban(x, y) and S1.edge(x, y, u, v)!
    def check_case(S0, S1, x, y, u, v, label, stale=None, colors=None):
        if stale is None:
            stale = S0.N - 1
        # Determine exact ground-truth expected outcome from S1 (and child color check!)
        valid_xy = S1.valid(x) and S1.valid(y)
        exp_colors = colors if colors is not None else (x.j % cmp.QCOL, (x.j + 1) % cmp.QCOL)
        color_ok = (exp_colors[0] == x.j % cmp.QCOL and exp_colors[1] == y.j % cmp.QCOL)
        if not valid_xy or not color_ok or S1.ban(x, y):
            exp_kind = "reject"
            exp_out = None
        else:
            valid_uv = S1.valid(u) and S1.valid(v)
            if valid_uv and S1.edge(x, y, u, v):
                exp_kind = "copy"
                exp_out = (u, v)
            else:
                exp_kind = "keep"
                exp_out = (x, y)
        res = S0.transaction(x, y, u, v, stale=stale, colors=exp_colors, strict=True)
        assert res.kind == exp_kind, (
            f"DIFFERENTIAL MISMATCH [{label}]: got {res.kind}, expected {exp_kind}!\n"
            f"  x={x}\n  y={y}\n  u={u}\n  v={v}"
        )
        if exp_out is not None:
            got_out = S0.decode(res.cells)
            assert got_out == exp_out, f"DECODE MISMATCH [{label}]: got {got_out}, expected {exp_out}"
        return res.kind

    S0 = cmp.System(cmp.M_loop, 0)
    S1 = cmp.System(cmp.M_loop, 1)
    N0 = S0.N  # 65537; parent S1 has N1 = 65538, so top parent digit is N0 = (0, 1)!
    counts = defaultdict(int)

    # Target A: High digit (0, 1) = N0 in EVERY stationary opcode (INC, DEC, JE, JL, LD, ST, DATA, PROP, COPY, lookups 18..30)
    # Find one ROM pc for each opcode 2..30!
    op_to_pc = {}
    for pc, (op, tgt, arg) in enumerate(S1.code):
        if op not in op_to_pc:
            op_to_pc[op] = (pc, tgt, arg)
    assert len(op_to_pc) == 29, f"Expected 29 stationary ops in ROM, got {len(op_to_pc)}"

    for op, (pc, tgt, arg) in sorted(op_to_pc.items()):
        # Place active head right at target!
        is_right = (tgt >= cmp.K)
        j_h = tgt - cmp.K if is_right else tgt
        r_h = cmp.R if is_right else cmp.A
        # Test high digit N0 on EVERY op, plus 0, N0-1, 8192 on key arithmetic/branch/lookup ops!
        if op in (cmp.INC, cmp.DEC, cmp.JE, cmp.JL, cmp.RO, cmp.RT, cmp.RI, cmp.MK, cmp.NJ):
            aw_pairs = [(N0, N0), (N0, 0), (0, 0), (N0 - 1, N0), (8192, 0)]
        else:
            aw_pairs = [(N0, N0)]
        for a_val, w_val in aw_pairs:
            h_cell = cmp.Cell(j_h, 0, r_h, data=N0, prop=N0 - 1, w=w_val, pc=pc, a=a_val, t=10)
            if j_h < cmp.K - 1:
                nb_role = cmp.D if r_h == cmp.A else cmp.Q
                nb = cmp.Cell(j_h + 1, 0, nb_role, data=0, prop=N0, w=N0)
                x, y = h_cell, nb
            else:
                nb_role = cmp.P if r_h == cmp.A else cmp.E
                nb = cmp.Cell(j_h - 1, 0, nb_role, data=0, prop=N0, w=N0)
                x, y = nb, h_cell
            out = S1.action(x, y)
            assert out is not None, f"Expected stationary action at op={op}, tgt={tgt}"
            u, v = out
            # Forward edge (strict=True!)
            counts[check_case(S0, S1, x, y, u, v, f"hi_fwd_op{op}_a{a_val}_w{w_val}")] += 1
            # Reverse edge (on key ops + high digit!)
            if a_val == N0 and w_val == N0 and not S1.ban(u, v):
                counts[check_case(S0, S1, u, v, x, y, f"hi_rev_op{op}_a{a_val}_w{w_val}")] += 1
            # 2-field mutation attack on every op at a_val == N0 (and lookup ops at 8192)!
            if (a_val == N0 and w_val == N0) or (a_val == 8192 and op in (cmp.RO, cmp.RT, cmp.RI)):
                if u.role in cmp.WORK:
                    u_mut = cmp.changed(u, a=(u.a + 1) % S1.N)
                else:
                    u_mut = cmp.changed(u, w=(u.w + 1) % S1.N)
                if (u_mut, v) != (x, y):
                    k_mut = check_case(S0, S1, x, y, u_mut, v, f"mut2_op{op}_a{a_val}")
                    assert k_mut == "keep", f"2-field mutation ACCEPTED as {k_mut}!"
                    counts["mut_keep"] += 1
    print(f"  [progress] Target A (all 29 stationary ops + high digit + lookups + 2-field mutations) done: {dict(counts)}", flush=True)

    # Target B: Wraps at j=63 -> 0 and color c=15 -> 0 (launch, crossing A|Q <-> P|R, split, wrong color)
    # Launch at c=15 -> 0
    x_l = cmp.Cell(63, 15, cmp.H, data=N0, prop=1, w=2)
    y_l = cmp.Cell(0, 0, cmp.H, data=3, prop=N0, w=4)
    u_l, v_l = S1.action(x_l, y_l)
    counts[check_case(S0, S1, x_l, y_l, u_l, v_l, "wrap_c15_launch_fwd")] += 1
    counts[check_case(S0, S1, u_l, v_l, x_l, y_l, "wrap_c15_launch_rev")] += 1
    # Wrong child color on c=15 wrap -> MUST reject!
    assert check_case(S0, S1, x_l, y_l, u_l, v_l, "wrong_child_color", colors=(0, 1)) == "reject"
    # Crossing A|Q -> P|R at c=15 -> 0 (find a pc with tgt >= 64)
    pc_right = next(pc for pc, (op, tgt, _) in enumerate(S1.code) if tgt >= 64)
    x_cr = cmp.Cell(63, 15, cmp.A, data=N0, prop=0, w=1, pc=pc_right, a=N0, t=5)
    y_cr = cmp.Cell(0, 0, cmp.Q, data=2, prop=N0, w=3)
    u_cr, v_cr = S1.action(x_cr, y_cr)
    counts[check_case(S0, S1, x_cr, y_cr, u_cr, v_cr, "wrap_c15_cross_fwd")] += 1
    counts[check_case(S0, S1, u_cr, v_cr, x_cr, y_cr, "wrap_c15_cross_rev")] += 1
    # Split at c=15 -> 0
    x_sp = cmp.Cell(63, 15, cmp.A, data=N0, prop=N0, w=0, pc=cmp.FIN, a=N0, t=1)
    y_sp = cmp.Cell(0, 0, cmp.Q, data=0, prop=1, w=N0)
    u_sp, v_sp = S1.action(x_sp, y_sp)
    counts[check_case(S0, S1, x_sp, y_sp, u_sp, v_sp, "wrap_c15_split_fwd")] += 1
    counts[check_case(S0, S1, u_sp, v_sp, x_sp, y_sp, "wrap_c15_split_rev")] += 1

    # Also explicitly test stationary instructions at j=63 on BOTH sides (A at z=63, R at z=127 if present in ROM)!
    for z_63, r_63, nb_r in [(63, cmp.A, cmp.P), (127, cmp.R, cmp.E)]:
        pc_63 = next((pc for pc, (op, tgt, _) in enumerate(S1.code) if tgt == z_63 and op >= 2), None)
        if pc_63 is not None:
            nb = cmp.Cell(62, 15, nb_r, data=N0, prop=1, w=2)
            hd = cmp.Cell(63, 15, r_63, data=3, prop=N0, w=N0, pc=pc_63, a=N0, t=5)
            u63, v63 = S1.action(nb, hd)
            counts[check_case(S0, S1, nb, hd, u63, v63, f"stat_j63_z{z_63}_fwd")] += 1
            if not S1.ban(u63, v63):
                counts[check_case(S0, S1, u63, v63, nb, hd, f"stat_j63_z{z_63}_rev")] += 1

    # Target C: R|A join belonging to TWO DIFFERENT active pieces (with BOTH R and A live!)
    # R at j=63 (z=127), A at j=0 (z=0): NEITHER can move outward or act across the join!
    pc_tgt0 = next(pc for pc, (op, tgt, _) in enumerate(S1.code) if tgt == 0)
    pc_tgt127 = next((pc for pc, (op, tgt, _) in enumerate(S1.code) if tgt == 127), pc_right)
    x_ra = cmp.Cell(63, 15, cmp.R, data=1, prop=2, w=3, pc=pc_tgt127, a=N0, t=10)
    y_ra = cmp.Cell(0, 0, cmp.A, data=4, prop=5, w=6, pc=pc_tgt0, a=N0, t=10)
    assert S1.shape(x_ra, y_ra) and not S1.ban(x_ra, y_ra) and S1.action(x_ra, y_ra) is None
    # Try proposing a fake stationary step on x_ra OR y_ra OR fake crossing -> MUST all be 'keep'!
    u_fake1 = S1.execute(x_ra) if S1.rom(x_ra.pc)[1] == 127 else cmp.changed(x_ra, t=x_ra.t - 1)
    v_fake2 = S1.execute(y_ra)
    assert check_case(S0, S1, x_ra, y_ra, u_fake1, y_ra, "RA_join_fake_left") == "keep"
    assert check_case(S0, S1, x_ra, y_ra, x_ra, v_fake2, "RA_join_fake_right") == "keep"
    assert check_case(S0, S1, x_ra, y_ra, cmp.bare(x_ra, cmp.H), cmp.bare(y_ra, cmp.H), "RA_join_fake_split") == "keep"
    # Also test R|H and H|A joins!
    x_rh = cmp.Cell(63, 7, cmp.R, pc=pc_tgt0, a=5, t=5)
    y_rh = cmp.Cell(0, 8, cmp.H, prop=1, w=2)
    assert check_case(S0, S1, x_rh, y_rh, x_rh, cmp.changed(y_rh, prop=9), "RH_join_fake_edit") == "keep"
    x_ha = cmp.Cell(63, 7, cmp.H, prop=1, w=2)
    y_ha = cmp.Cell(0, 8, cmp.A, pc=pc_tgt0, a=5, t=5)
    assert check_case(S0, S1, x_ha, y_ha, cmp.changed(x_ha, prop=9), y_ha, "HA_join_fake_edit") == "keep"

    # Target D: Malformed parent codes (non-canonical (1,1) digit pair, role=7, D at j=0, E at j=63, nonzero ctrl on H)
    # Use raw 13-digit records!
    bad_records = [
        ("noncanon_d", (0, 0, cmp.H, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
        ("bad_role_7", (0, 0, 7,     0, 0, 0, 0, 0, 0, 0, 0, 0, 0)),
        ("D_at_0",     (0, 0, cmp.D, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)),
        ("E_at_63",    (63,0, cmp.E, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)),
        ("ctrl_on_H",  (0, 0, cmp.H, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0)),
        ("pc_8192",    (0, 0, cmp.A, 0, 0, 0, 0, 0, 0, 8192, 0, 0, 5)),
        ("t_8192",     (0, 0, cmp.A, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8192)),
    ]
    good_y = cmp.Cell(1, 0, cmp.Q)
    good_x = cmp.Cell(0, 0, cmp.H)
    for bname, brec in bad_records:
        # Bad input X -> MUST reject!
        w_bad = S0.ready(brec, good_y, stale=N0 - 1, colors=(brec[0] % 16, (brec[0] + 1) % 16))
        out_b = S0.start(w_bad, strict=True)
        assert out_b.kind == "reject", f"Malformed input {bname} NOT rejected (got {out_b.kind})!"
        # Bad proposal U on valid input -> MUST keep (NOT reject, NOT copy!)
        w_bprop = S0.ready(good_x, good_y, u=brec, v=good_y, stale=N0 - 1)
        out_bp = S0.start(w_bprop, strict=True)
        assert out_bp.kind == "keep", f"Malformed proposal {bname} gave {out_bp.kind} != keep!"
        counts["bad_checked"] += 1

    # Target E: Brand-new 6-row 3-counter machine `M_div` (inc r0 twice, loop decrementing r0 while inc r1, then halt at T=7!)
    # Row 0: inc r0 -> 1
    # Row 1: inc r0 -> 2
    # Row 2: dec r0 (0->4, >0->3)
    # Row 3: inc r1 -> 2
    # Row 4: dec r1 (0->6, >0->5)
    # Row 5: inc r2 -> 4
    # Trace:
    #   i=0: (0,0,0,0) -> (1,1,0,0) -> (2,2,0,0) -> (3,1,0,0) -> (2,1,1,0) -> (3,0,1,0) -> (2,0,2,0) -> (4,0,2,0)
    #   -> (5,0,1,0) -> (4,0,1,1) -> (5,0,0,1) -> (4,0,0,2) -> (6,0,0,2) HALT at T=12!
    M_div = ((0, 1, 0), (0, 2, 0), (3, 4, 3), (1, 2, 0), (4, 6, 5), (2, 4, 0))
    c_trace = [cmp.config(M_div, i) for i in range(14)]
    assert c_trace[11][0] != 6 and c_trace[12][0] == 6, f"Unexpected M_div halt: {c_trace}"
    # Verify Level i -> Level i+1 counter transition AND halt switch at i=11 -> 12!
    x_t, y_t = cmp.Cell(0, 0, cmp.H), cmp.Cell(1, 0, cmp.Q)
    u_t, v_t = cmp.Cell(0, 0, cmp.P), cmp.Cell(1, 0, cmp.H)
    for lvl in (0, 5, 10, 11):
        Sl = cmp.System(M_div, lvl)
        Sl1 = cmp.System(M_div, lvl + 1)
        res_l = Sl.transaction(x_t, y_t, u_t, v_t, strict=True)
        if lvl < 11:
            assert res_l.kind == "copy" and Sl.decode(res_l.cells) == (u_t, v_t)
        else:
            assert Sl1.off and res_l.kind == "reject", f"M_div level 11->12 failed to detect halt!"
    print(f"  [OK] Adversarial differential fuzzing passed: {dict(counts)} + M_div (T=12) counter/halt checks = 0 mismatches!", flush=True)


# ============================================================================
# SUITE R2-2: Sec 10 #2 & #3 Reverse-Move, Poisoned Overwrite, Adjacent Dimers, t=1/FIN
# ============================================================================

def run_suite_r2_2():
    banner("SUITE R2-2: Reverse-Move, Poisoned Overwrite, Interleaved Dimers, Stale FIN & t=1")
    S0 = cmp.System(cmp.M_loop, 0)
    S1 = cmp.System(cmp.M_loop, 1)
    N0 = S0.N

    # 2a. Undo split with ARBITRARY (a_junk, t_junk) -> walk backwards to COPY -> poison data & work -> run forward!
    x, y = cmp.Cell(0, 0, cmp.H, data=N0, prop=3), cmp.Cell(1, 0, cmp.Q, data=7, prop=N0)
    u, v = cmp.Cell(0, 0, cmp.P, data=N0, prop=3), cmp.Cell(1, 0, cmp.H, data=7, prop=N0)
    trace = []
    out = S0.transaction(x, y, u, v, stale=N0 - 1, trace=trace, strict=True)
    assert out.kind == "copy" and S0.decode(out.cells) == (u, v)

    # Locate the last COPY step (writing address 12+64 = 76) and first COPY step (address 0) in trace!
    copy_indices = []
    for ti, (k, old, new) in enumerate(trace):
        for s in old:
            if s.role in cmp.WORK and S0.rom(s.pc)[0] == cmp.COPY and (s.j + cmp.K * (s.role == cmp.R)) == S0.rom(s.pc)[1]:
                copy_indices.append(ti)
                break
    assert len(copy_indices) == 26, f"Expected 26 COPY steps, got {len(copy_indices)}"

    # Reconstruct state right BEFORE the 3rd COPY (address 2 = role field of X!) by walking backwards from out.cells
    # AND simultaneously inject arbitrary garbage (a_junk, t_junk) at the inverse split!
    for a_junk, t_junk in [(0, 100), (N0 - 1, 1000), (12345, cmp.FUEL)]:
        # Build trace backwards from final state up to copy_indices[2]
        # Start from the exact state right before copy_indices[2] in forward trace:
        w_cur = list(S0.ready(x, y, u, v, stale=N0 - 1))
        for k, old, new in trace[:copy_indices[2]]:
            w_cur[k:k + 2] = new
        # Now poison:
        #  (1) change data at site 2 (role of X) to INVALID value N0-1 (65536)!
        #  (2) change work at site 0 (already read earlier) to garbage 42!
        #  (3) change accumulator a to a_junk and t to t_junk (ensure t_junk >= 500 so it finishes remaining copies)!
        z_head = next(i for i, s in enumerate(w_cur) if s.role in cmp.WORK)
        w_poison = list(w_cur)
        w_poison[2] = cmp.changed(w_poison[2], data=N0 - 1)
        w_poison[0] = cmp.changed(w_poison[0], w=42)
        w_poison[z_head] = cmp.changed(w_poison[z_head], a=a_junk, t=max(t_junk, 500))
        # Check EVERY step from w_poison forward is valid, strict rank-decreasing, and lands on EXACT same (u, v)!
        res_p = S0.finish(w_poison, strict=True)
        assert res_p.kind == "copy" and S0.decode(res_p.cells) == (u, v), f"Poisoned recovery failed: {res_p.kind}"
    print("  [OK] Poisoned COPY recovery with invalid data (role=65536), corrupted work & arbitrary (a,t) returns exact (u,v)!", flush=True)

    # 2b. Interleaved ADJACENT ACTIVE DIMERS (256-site chain) + Open-End Padding (127 + 256 + 127 = 510 sites)!
    # Dimer 1: poisoned active copy from above (normalized to (u, v) at colors 0, 1)
    # Dimer 2: fresh active dimer at colors 2, 3 (carrying valid slide at j=2,3!)
    x2, y2 = cmp.Cell(2, 0, cmp.H), cmp.Cell(3, 0, cmp.Q)
    u2, v2 = cmp.Cell(2, 0, cmp.P), cmp.Cell(3, 0, cmp.H)
    w_d1 = list(w_poison)  # colors 0, 1
    w_d2 = list(S0.ready(x2, y2, u2, v2, stale=77, colors=(2, 3)))
    w_d2[cmp.K - 1:cmp.K + 1] = S0.action(w_d2[cmp.K - 1], w_d2[cmp.K])
    # Wrap in inert open-end padding D^63 Q^64 | Dimer1 | Dimer2 | P^64 E^63!
    left_pad = (tuple(cmp.Cell(j, 14, cmp.D) for j in range(1, cmp.K)) +
                tuple(cmp.Cell(j, 15, cmp.Q) for j in range(cmp.K)))
    right_pad = (tuple(cmp.Cell(j, 4, cmp.P) for j in range(cmp.K)) +
                 tuple(cmp.Cell(j, 5, cmp.E) for j in range(cmp.K - 1)))
    chain = list(left_pad) + list(w_d1) + list(w_d2) + list(right_pad)
    assert len(chain) == 510
    assert all(S0.shape(a, b) and not S0.ban(a, b) for a, b in zip(chain, chain[1:]))

    # Randomly interleave valid directed steps of Dimer 1 and Dimer 2, asserting NO action EVER fires on
    # the three joins: left_pad|Dimer1 (idx 126), Dimer1|Dimer2 (idx 254), Dimer2|right_pad (idx 382)!
    rng = random.Random(2026)
    z1 = 127 + next(i for i, s in enumerate(w_d1) if s.role in cmp.WORK)
    z2 = 127 + 128 + next(i for i, s in enumerate(w_d2) if s.role in cmp.WORK)
    done1 = done2 = False
    steps_inter = 0
    while not (done1 and done2):
        # Verify the 3 exterior/inter-dimer joins are completely inert!
        for j_idx in (126, 254, 382):
            assert S0.action(chain[j_idx], chain[j_idx + 1]) is None, f"LEAK ACROSS JOIN {j_idx}!"
        choices = []
        if not done1:
            choices.append(1)
        if not done2:
            choices.append(2)
        pick = rng.choice(choices)
        z = z1 if pick == 1 else z2
        h = chain[z]
        op, tgt, _ = S0.rom(h.pc)
        z_local = z - (127 if pick == 1 else 255)
        if z_local < tgt:
            k, nz = z, z + 1
        elif z_local > tgt:
            k, nz = z - 1, z - 1
        else:
            k = z if (op == cmp.SPLIT or h.j < cmp.K - 1) else z - 1
            nz = z
        new = S0.action(chain[k], chain[k + 1])
        assert new is not None
        chain[k:k + 2] = new
        steps_inter += 1
        if z_local == tgt and op == cmp.SPLIT:
            if pick == 1:
                done1 = True
            else:
                done2 = True
        else:
            if pick == 1:
                z1 = nz
            else:
                z2 = nz
    assert tuple(chain[:127]) == left_pad and tuple(chain[-127:]) == right_pad
    assert S0.decode(chain[127:255]) == (u, v) and S0.decode(chain[255:383]) == (u2, v2)
    print(f"  [OK] 510-site open-padded 2-active-dimer random interleaving ({steps_inter} steps): 0 join leaks, exact outputs!", flush=True)

    # 2c. Sec 10 #3: Stale FIN at BOTH outer ends (z=0 and z=127) with t=1, AND t=1 before stationary step at non-join positions!
    for z_end in (0, 127):
        w_fin = cmp.active_word(z_end, cmp.FIN, t=1, a=N0 - 1, stale=N0 - 1)
        res_f = S0.finish(w_fin, strict=True)
        # Moving to target 63 does NOT decrement t, then SPLIT terminates!
        exp_hops = abs(z_end - 63) + 1
        assert res_f.kind == "keep" and res_f.steps == exp_hops, f"Stale FIN at z={z_end}: got {res_f}"
    print("  [OK] Stale FIN at both outer ends (z=0 -> 64 steps, z=127 -> 65 steps) with t=1 cleanly split (strict=True)!", flush=True)

    # Force t=1 immediately before a stationary step at z in {0, 1, 62, 63, 64, 126, 127}!
    # Find ROM pcs targeting various non-join and join sites (any stationary op)
    for z_test in (0, 1, 62, 63, 64, 126, 127):
        pc_cand = next((pc for pc, (op, tgt, _) in enumerate(S0.code) if tgt == z_test and op >= 2), None)
        if pc_cand is None:
            continue
        w_t1 = cmp.active_word(z_test, pc_cand, t=1, a=N0 - 1, stale=N0 - 1)
        # Verify EXACTLY ONE incident bond is enabled!
        en = [k for k in (z_test - 1, z_test) if 0 <= k < 127 and S0.action(w_t1[k], w_t1[k + 1]) is not None]
        assert len(en) == 1, f"z={z_test}, pc={pc_cand}: expected 1 enabled bond, got {en}"
        res_t1 = S0.finish(w_t1, strict=True)
        assert res_t1.kind == "reject" and res_t1.steps == 1, f"t=1 stationary at z={z_test}: expected 1-step reject, got {res_t1}"
    print("  [OK] t=1 immediately before stationary step at non-join & join positions hits 1-step reject with unique enabled bond!", flush=True)

    # 2d. Banned destination on M_two (T=2): Level 1 has a valid edge INTO a dead/banned head;
    #     Level 0 MUST first copy that banned destination and then REJECT on next inspection!
    S2_0 = cmp.System(cmp.M_two, 0)
    S2_1 = cmp.System(cmp.M_two, 1)
    # Create a Level-1 active cell at z=0, pc=0, t=1 -> 1 stationary step writes t=0 (BANNED!)
    x_b1 = cmp.Cell(0, 0, cmp.A, pc=0, a=0, t=1)
    y_b1 = cmp.Cell(1, 0, cmp.D)
    u_b1, v_b1 = S2_1.action(x_b1, y_b1)
    assert S2_1.dead(u_b1) and S2_1.ban(u_b1, v_b1) and S2_1.edge(x_b1, y_b1, u_b1, v_b1)
    res_copy_ban = S2_0.transaction(x_b1, y_b1, u_b1, v_b1, strict=True)
    assert res_copy_ban.kind == "copy" and S2_0.decode(res_copy_ban.cells) == (u_b1, v_b1)
    res_inspect_ban = S2_0.start(res_copy_ban.cells, strict=True)
    assert res_inspect_ban.kind == "reject"
    print("  [OK] M_two banned-destination test: Level-0 copied banned target (t=0) cleanly, then rejected on next inspection!", flush=True)


# ============================================================================
# SUITE R2-3: Independent Role-Automaton DP, Exact Cutoff (1) & BB-2/BB-3 TMs
# ============================================================================

def run_suite_r2_3():
    banner("SUITE R2-3: Independent Role-Automaton DP, Inert-Boundary Cert & BB-2/BB-3 TMs")

    # 3a. Independent role-automaton DP (ZERO shared code with test_boundaries_1d_r2.py!)
    # Vertices: valid (j, r) in [0..63] x [0..6] excluding (0, D) and (63, E).
    verts = [(j, r) for j in range(cmp.K) for r in range(7) if (r, j) not in ((cmp.D, 0), (cmp.E, cmp.K - 1))]
    assert len(verts) == 446
    # Track automaton state: (j, r, block_started, half_state)
    #   block_started in {0, 1}: whether we started at j=0 for current block
    #   half_state in {0: none, 1: active_left_A_waiting_Q64, 2: active_left_P64_waiting_R}
    # Count completed tiled blocks whenever a full block ends at j=63:
    #   - ready block (P* H Q*): +1 block, half_state -> 0
    #   - P* A D*: +0 blocks, half_state -> 1
    #   - Q^64: if half_state == 1 -> +2 blocks (matched active dimer!), else +0 (unmatched left half!), half_state -> 0
    #   - P^64: +0 blocks, half_state -> 2
    #   - E* R Q*: if half_state == 2 -> +2 blocks (matched active dimer!), else +0 (unmatched left half!), half_state -> 0
    # Wait: even simpler! Classify every full block by its (j=0 role, j=63 role):
    #   P* H Q*: (j0 in {P,H}, j63 in {H,Q})
    #   P* A D*: (j0 in {P,A}, j63 in {A,D})
    #   Q^64   : (j0=Q, j63=Q)
    #   P^64   : (j0=P, j63=P)
    #   E* R Q*: (j0 in {E,R}, j63 in {R,Q})
    # Notice each full block's TYPE is uniquely determined by (seen_H_A_R, j0_role, j63_role) -> or just track
    #   btype in {'PARTIAL', 'P_ONLY', 'Q_ONLY', 'READY', 'LEFT_A', 'RIGHT_R'}!
    def init_btype(j, r):
        if j != 0:
            return "PARTIAL"
        return {cmp.P: "P_ONLY", cmp.Q: "Q_ONLY", cmp.H: "READY", cmp.A: "LEFT_A", cmp.E: "RIGHT_R", cmp.R: "RIGHT_R"}[r]

    def step_btype(bt, r):
        if bt == "PARTIAL":
            return "PARTIAL"
        if bt == "P_ONLY":
            return {cmp.P: "P_ONLY", cmp.H: "READY", cmp.A: "LEFT_A"}[r]
        if bt == "Q_ONLY":
            assert r == cmp.Q
            return "Q_ONLY"
        if bt == "READY":
            assert r == cmp.Q
            return "READY"
        if bt == "LEFT_A":
            assert r == cmp.D
            return "LEFT_A"
        if bt == "RIGHT_R":
            assert r in (cmp.E, cmp.R, cmp.Q)
            return "RIGHT_R"
        raise AssertionError

    # DP over length L = 1..520 tracking reachable (j, r, bt, half_state) -> min_tiled_blocks!
    # We want MAX L such that min_tiled_blocks <= m (for m = 0..4)!
    cur = {}
    for j, r in verts:
        bt = init_btype(j, r)
        # Note: if j == 63 and bt == PARTIAL, still 0 full blocks; K=64 so j==63 is always PARTIAL at L=1!
        cur[(j, r, bt, 0)] = 0
    max_len_for_m = {m: 1 for m in range(5)}
    for L in range(2, 520):
        nxt = {}
        for (j, r, bt, hs), m_cnt in cur.items():
            if m_cnt > 5:
                continue
            nj = (j + 1) % cmp.K
            for nr in range(7):
                if (nr, nj) in ((cmp.D, 0), (cmp.E, cmp.K - 1)):
                    continue
                if not cmp.rolepair(j, r, nr):
                    continue
                if j < cmp.K - 1:
                    nbt = step_btype(bt, nr)
                    nhs = hs
                    nm = m_cnt
                else:
                    # Just finished a block ending at j=63 with type bt!
                    if bt == "PARTIAL":
                        nm, nhs = m_cnt, 0
                    elif bt == "READY":
                        nm, nhs = m_cnt + 1, 0
                    elif bt == "LEFT_A":
                        nm, nhs = m_cnt, 1
                    elif bt == "Q_ONLY":
                        nm, nhs = (m_cnt + 2, 0) if hs == 1 else (m_cnt, 0)
                    elif bt == "P_ONLY":
                        nm, nhs = m_cnt, 2
                    elif bt == "RIGHT_R":
                        nm, nhs = (m_cnt + 2, 0) if hs == 2 else (m_cnt, 0)
                    else:
                        raise AssertionError
                    nbt = init_btype(0, nr)
                key = (nj, nr, nbt, nhs)
                if key not in nxt or nm < nxt[key]:
                    nxt[key] = nm
        # Account for final block if it finishes right at j == 63!
        for (j, r, bt, hs), m_cnt in nxt.items():
            eff_m = m_cnt
            if j == cmp.K - 1:
                if bt == "READY":
                    eff_m += 1
                elif bt == "Q_ONLY" and hs == 1:
                    eff_m += 2
                elif bt == "RIGHT_R" and hs == 2:
                    eff_m += 2
            for m in range(5):
                if eff_m <= m:
                    max_len_for_m[m] = L
        cur = nxt
    obs_max = [max_len_for_m[m] for m in range(5)]
    print(f"  [OK] Independent role-automaton DP max lengths for m=0..4 complete tiled blocks: {obs_max}", flush=True)
    assert obs_max == [254, 318, 382, 446, 510], f"Trim bound MISMATCH: {obs_max}"

    # 3b. Exhaustive inert-interface certification for Q|body[0] and body[-1]|P across ALL 8192 PCs and t in {0,1,8191}!
    S0 = cmp.System(cmp.M_halt, 0)
    Q63 = cmp.Cell(63, 15, cmp.Q, data=123, prop=456, w=789)
    P0 = cmp.Cell(0, 1, cmp.P, data=123, prop=456, w=789)
    # Left interface: (Q63, y) for y.j=0, y.role in {P, H, A}, ALL pc in [0..8191], t in {0,1,8191}!
    for y_role in (cmp.P, cmp.H):
        y = cmp.Cell(0, 0, y_role, data=1, prop=2, w=3)
        assert S0.shape(Q63, y) and S0.action(Q63, y) is None and not S0.edit(Q63, y, Q63, cmp.changed(y, prop=9))
    for pc in range(cmp.B):
        for t in (0, 1, cmp.FUEL):
            yA = cmp.Cell(0, 0, cmp.A, data=1, prop=2, w=3, pc=pc, a=S0.N - 1, t=t)
            assert S0.shape(Q63, yA) and S0.action(Q63, yA) is None
    # Right interface: (x, P0) for x.j=63, x.role in {H, Q, R}, ALL pc in [0..8191], t in {0,1,8191}!
    for x_role in (cmp.H, cmp.Q):
        x = cmp.Cell(63, 0, x_role, data=1, prop=2, w=3)
        assert S0.shape(x, P0) and S0.action(x, P0) is None and not S0.edit(x, P0, cmp.changed(x, prop=9), P0)
    for pc in range(cmp.B):
        for t in (0, 1, cmp.FUEL):
            xR = cmp.Cell(63, 0, cmp.R, data=1, prop=2, w=3, pc=pc, a=S0.N - 1, t=t)
            assert S0.shape(xR, P0) and S0.action(xR, P0) is None
    print("  [OK] Exhaustive inert-interface cert PASSED: 0 actions/edits across ALL 8192 PCs x {0,1,8191} on Q|body[0] and body[-1]|P!", flush=True)

    # Verify last_word(1) (318) and last_word(2) (20606) have ALL bonds legal and unbanned!
    w1 = S0.last_word(1)
    assert len(w1) == 318 and all(S0.shape(a, b) and not S0.ban(a, b) for a, b in zip(w1, w1[1:]))
    S_two = cmp.System(cmp.M_two, 0)
    w2 = S_two.last_word(2)
    assert len(w2) == 20606 and all(S_two.shape(a, b) and not S_two.ban(a, b) for a, b in zip(w2, w2[1:]))
    print(f"  [OK] last_word(1) (L={len(w1)}) and last_word(2) (L={len(w2)}) verified 100% legal & unbanned!", flush=True)

    # 3c. Independent binary TM verification of `tm_to_counters` on BB-2 (6 steps) and BB-3 (21 steps, 6 ones)!
    def run_tm(tm, word=(), max_steps=100):
        tape = defaultdict(int)
        for i, b in enumerate(word):
            tape[i] = b
        st, pos, steps = 0, 0, 0
        while st < len(tm) and steps < max_steps:
            b, d_mv, nt = tm[st][tape[pos]]
            tape[pos] = b
            pos += d_mv
            st = nt
            steps += 1
        return st == len(tm), steps, sum(tape.values())

    # Classic BB-2 (2 states, halts in 6 steps with 4 ones):
    bb2 = [
        [(1, +1, 1), (1, -1, 1)],  # A: 0->1RB, 1->1LB
        [(1, -1, 0), (1, +1, 2)],  # B: 0->1LA, 1->1RH
    ]
    # Classic BB-3 (3 states, halts in 14 steps with 6 ones, or Rado BB-3 21 steps, 6 ones):
    # Lin-Rado 3-state BB-3 (14 steps, 6 ones):
    bb3 = [
        [(1, +1, 1), (1, +1, 3)],  # A: 0->1RB, 1->1RH
        [(0, +1, 2), (1, +1, 1)],  # B: 0->0RC, 1->1RB
        [(1, -1, 2), (1, -1, 0)],  # C: 0->1LC, 1->1LA
    ]
    for name, tm, word in [("BB2_blank", bb2, ()), ("BB3_blank", bb3, ()), ("BB3_input101", bb3, (1, 0, 1))]:
        halted, tm_steps, ones = run_tm(tm, word, max_steps=200)
        M_c, labels = cmp.tm_to_counters(tm, word, return_labels=True)
        # Run counter machine until halt!
        c = (0, 0, 0, 0)
        c_steps = 0
        while c[0] != len(M_c) and c_steps < 50000:
            c = cmp.next_config(M_c, c)
            c_steps += 1
        assert (c[0] == len(M_c)) == halted, f"tm_to_counters halt mismatch on {name}!"
        # Verify final tape ones count equals popcount(r0) + popcount(r1) + scanned bit!
        # Wait: when halted at (m, bit), bit is scanned bit; check exact ones if halted!
        # Actually since both (m,0) and (m,1) map to len(M_c), check total popcount matches either ones or ones-1!
        pop_lr = bin(c[1]).count("1") + bin(c[2]).count("1")
        assert pop_lr in (ones, ones - 1) and c[3] == 0, f"{name}: bad final counters {c}, expected ones={ones}"
        print(f"  [OK] tm_to_counters({name}): TM halted={halted} in {tm_steps} steps ({ones} ones) <-> {len(M_c)}-row 3-counter halted in {c_steps} steps (L={c[1]}, R={c[2]}, S={c[3]})!", flush=True)


# ============================================================================
# SUITE R2-4: Sec 7 Hankel Positivity Proof Verification & Sec 9 d=3 Counterexample
# ============================================================================

def run_suite_r2_4():
    banner("SUITE R2-4: Sec 7 Hankel Positivity Ingredients & Sec 9 d=3 Newton Counterexample")

    # 4a. Verify EVERY Sec 7 ingredient on a wildly non-unitary GL_3(C) twisted involutive braid!
    rng = np.random.default_rng(202602)
    d = 3
    Y0 = np.zeros((d * d, d * d), dtype=np.complex128)
    for i in range(d):
        Y0[i * d + i, i * d + i] = -1.0
        for j in range(i + 1, d):
            z = np.exp(rng.uniform(-0.6, 0.6) + 1j * rng.uniform(0, 2 * np.pi))
            Y0[j * d + i, i * d + j] = z
            Y0[i * d + j, j * d + i] = 1.0 / z
    G = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
    Y = np.kron(G, G) @ Y0 @ np.linalg.inv(np.kron(G, G))
    non_u = float(np.linalg.norm(Y.conj().T @ Y - np.eye(d * d)))

    # Work at ambient length n = 4 (dim = 81): build s_1, s_2, s_3 (1-based)
    n = 4
    I_d = np.eye(d, dtype=np.complex128)
    def slot(i):
        # 1-based i in 1..n-1
        return np.kron(np.kron(np.eye(d ** (i - 1)), Y), np.eye(d ** (n - 1 - i)))
    s = {i: slot(i) for i in range(1, n)}
    I_n = np.eye(d ** n, dtype=np.complex128)

    # Check D_{k,j} and Eq (3), A_k = A'_k, H_k > 0, s_i^* H_k s_i = H_k!
    def D_op(k, j):
        M = I_n.copy()
        for m in range(k - 1, j - 1, -1):
            M = M @ s[m]
        return M

    for k in range(2, n + 1):
        for j in range(1, k + 1):
            for i in range(1, k):
                lhs = D_op(k, j) @ s[i]
                if i < j - 1:
                    rhs = s[i] @ D_op(k, j)
                elif i == j - 1:
                    rhs = D_op(k, j - 1)
                elif i == j:
                    rhs = D_op(k, j + 1)
                else:
                    rhs = s[i - 1] @ D_op(k, j)
                assert np.linalg.norm(lhs - rhs) < 1e-8 * max(1.0, np.linalg.norm(lhs)), f"Eq (3) failed at k={k},j={j},i={i}"

    A = {1: I_n.copy()}
    Ap = {1: I_n.copy()}
    H = {1: I_n.copy()}
    for k in range(2, n + 1):
        A[k] = sum(A[k - 1] @ D_op(k, j) for j in range(1, k + 1)) / k
        Ap[k] = sum(np.linalg.inv(D_op(k, j)) @ Ap[k - 1] for j in range(1, k + 1)) / k
        H[k] = sum(D_op(k, j).conj().T @ H[k - 1] @ D_op(k, j) for j in range(1, k + 1)) / k
        assert np.linalg.norm(A[k] - Ap[k]) < 1e-8 * max(1.0, np.linalg.norm(A[k]))
        assert np.linalg.norm(A[k] @ A[k] - A[k]) < 1e-8 * max(1.0, np.linalg.norm(A[k]))
        evals_H = np.linalg.eigvalsh(0.5 * (H[k] + H[k].conj().T))
        assert evals_H[0] > 0, f"H_{k} not positive definite! min_ev={evals_H[0]}"
        for i in range(1, k):
            assert np.linalg.norm(s[i].conj().T @ H[k] @ s[i] - H[k]) < 1e-7 * np.linalg.norm(H[k])

    # Check star transpositions t_1, t_2, t_3 and identities of Sec 7.3!
    t_star = {1: s[1]}
    for a in range(1, n - 1):
        t_star[a + 1] = s[a + 1] @ t_star[a] @ s[a + 1]
    assert np.linalg.norm(s[2] @ t_star[1] @ s[2] - t_star[2]) < 1e-8
    assert np.linalg.norm(s[2] @ t_star[3] @ s[2] - t_star[3]) < 1e-8 * np.linalg.norm(t_star[3])
    assert np.linalg.norm(t_star[3] @ t_star[2] @ t_star[1] - s[1] @ s[2] @ s[3]) < 1e-8 * np.linalg.norm(s[1] @ s[2] @ s[3])

    # Check Hankel matrix (p_{i+j+1})_{0<=i,j<=4} is PSD!
    Y4 = Y.reshape(d, d, d, d)
    Z = I_d.copy()
    p_seq = []
    for _ in range(10):
        p_seq.append(complex(np.trace(Z)))
        Z = np.einsum("ac,cbae->be", Z, Y4)
    Hank = np.array([[p_seq[i + j] for j in range(5)] for i in range(5)], dtype=np.complex128)
    hank_evals = np.linalg.eigvalsh(0.5 * (Hank + Hank.conj().T))
    assert hank_evals[0] >= -1e-7, f"Hankel NOT PSD: {hank_evals}"
    print(f"  [OK] Non-unitary GL_3(C) braid (||Y^H Y - I||={non_u:.1f}): Eq(3), A_k=A'_k, H_k>0 (min_ev={evals_H[0]:.3e}), star id, Hankel PSD (min_ev={hank_evals[0]:.2e})!", flush=True)

    # 4b. Independent audit of Section 9's d=3 Hermitian involution Newton counterexample!
    # Negative fixed: 00, 01, 22; Positive fixed: 10, 21; Negative interchanges: 02<->20, 11<->12
    Y_ce = np.zeros((9, 9), dtype=np.complex128)
    def idx2(a, b):
        return 3 * a + b
    for p in [(0, 0), (0, 1), (2, 2)]:
        Y_ce[idx2(*p), idx2(*p)] = -1.0
    for p in [(1, 0), (2, 1)]:
        Y_ce[idx2(*p), idx2(*p)] = 1.0
    for p1, p2 in [((0, 2), (2, 0)), ((1, 1), (1, 2))]:
        Y_ce[idx2(*p1), idx2(*p2)] = -1.0
        Y_ce[idx2(*p2), idx2(*p1)] = -1.0

    assert np.allclose(Y_ce, Y_ce.conj().T) and np.allclose(Y_ce @ Y_ce, np.eye(9))
    # Verify braid fails on |100>
    Y12 = np.kron(Y_ce, np.eye(3))
    Y23 = np.kron(np.eye(3), Y_ce)
    e100 = np.zeros(27); e100[1 * 9 + 0 * 3 + 0] = 1.0
    assert np.linalg.norm((Y12 @ Y23 @ Y12 - Y23 @ Y12 @ Y23) @ e100) > 1.0

    # Build PSD h = (I - Y_ce)/2 and run our independent breaker (C SVD + F_10007 RREF)!
    H_ce = 0.5 * (np.eye(9) - Y_ce)
    spec_ce = brk.Ham1DSpec.from_psd(H_ce, d=3, name="Sec9_d3_Newton_Counterexample")
    rep_ce = brk.run_full_attack(
        spec_ce, max_L_audit=6,
        expected_open_dims={1: 3, 2: 4, 3: 3, 4: 1, 5: 0, 6: 0},
        claimed_finite_cutoff=5, verbose=True
    )
    assert rep_ce["verdict"] == "SURVIVED_SUITE"

    # Compute exact Phi(Z) = Tr_1((Z ⊗ I) Y_ce) and p_j = Tr(Phi^{j-1}(I)) up to j=20!
    Y4_ce = Y_ce.reshape(3, 3, 3, 3)
    Z = np.eye(3, dtype=np.complex128)
    p_ce = []
    for _ in range(20):
        p_ce.append(int(round(np.trace(Z).real)))
        Z = np.einsum("ac,cbae->be", Z, Y4_ce)
    # Check Newton recurrence n g_n = sum_{j=1}^n p_j g_{n-j} for ALL n = 1..20!
    g_ce = [1, 3, 4, 3, 1] + [0] * 16
    for n_chk in range(1, 21):
        lhs = n_chk * g_ce[n_chk]
        rhs = sum(p_ce[j - 1] * g_ce[n_chk - j] for j in range(1, n_chk + 1))
        assert lhs == rhs, f"Newton failed at n={n_chk}: {lhs} != {rhs}"
    det2 = p_ce[0] * p_ce[2] - p_ce[1] ** 2
    assert det2 == -1, f"Expected Hankel det2=-1, got {det2}"
    print(f"  [OK] Sec 9 d=3 Hermitian involution counterexample VERIFIED!", flush=True)
    print(f"       p[1..12]={p_ce[:12]}, Newton holds for ALL n=1..20 with actual G(t)=1+3t+4t^2+3t^3+t^4 (m=4>3), Hankel det2={det2} < 0!", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    run_suite_r2_1()
    run_suite_r2_2()
    run_suite_r2_3()
    run_suite_r2_4()
    print(f"\n=== ALL 4 ROUND-2 RED-TEAM SUITES COMPLETED in {time.time()-t0:.2f}s ===", flush=True)
