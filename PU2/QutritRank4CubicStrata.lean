module

public import PU2.QutritRank4CertificateArithmetic

@[expose] public section


/-!
# Sharp cubic strata for the rank-four qutrit cutoff

These two positive semidefinite operators use the smooth seven-site
example and the eight-site example 8D. Every step verifies the integer
basis and all row operations for the new bond. The final theorem gives
the set of all valid test lengths, including automatic survival at
cubic dimension seven and higher.
-/

namespace PU2
open scoped ComplexOrder

namespace QCert

namespace Smooth

def R : Rows 4 := readRows [
    [-792,-372,768,-76,1130,52,0,0,0],
    [-744,-418,764,-136,1121,0,52,0,0],
    [-176,-100,136,-40,254,0,0,52,0],
    [-280,-256,344,-92,592,0,0,0,52]]

lemma step1 : Step (op R) 0 start := first _

def T2 : Transfer 3 5 := readTransfer [
    [57,71,7,5,-35],
    [-218,474,-102,-82,-66],
    [-6,262,-58,50,34],
    [312,-248,72,24,88],
    [128,0,0,0,0],
    [0,128,0,0,0],
    [0,0,32,0,0],
    [0,0,0,128,0],
    [0,0,0,0,128]]

def free2 : Fin 5 → Coords 3 := ![(1,1),(1,2),(2,0),(2,1),(2,2)]

def Z2 : Coords 3 → Comb 4 1 := readComb [
    [(-5,0,0),(-71,2,0),(35,3,0)],
    [(41,0,0),(-237,2,0),(33,3,0)],
    [(-25,0,0),(64,1,0),(-131,2,0),(-17,3,0)],
    [(-3,0,0),(31,2,0),(-11,3,0)],
    [],
    [],
    [],
    [],
    []]

lemma step2 : Step (op R) 1 T2 :=
  advance step1 T2 free2 Z2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T3 : Transfer 5 4 := readTransfer [
    [0,0,12,-4],
    [2,2,-74,-66],
    [8,8,-344,-280],
    [0,-4,22,-10],
    [2,6,-60,-36],
    [0,-1,-5,-1],
    [1,2,-26,-34],
    [4,10,-142,-182],
    [0,1,17,13],
    [1,0,0,0],
    [0,-4,-8,-8],
    [0,4,8,8],
    [0,24,0,0],
    [0,0,48,0],
    [0,0,0,48]]

def free3 : Fin 4 → Coords 5 := ![(1,4),(2,2),(2,3),(2,4)]

def Z3 : Coords 5 → Comb 4 3 := readComb [
    [(519005131008,0,0),(-493488891154,0,1),(277198269666,0,2),(-238875442992,1,0),(457219257122,1,1),(-424044708030,1,2),(-235676696544,2,0),(-497696631241,2,1),(640457567199,2,2),(-540208481448,3,0),(352096415848,3,1)],
    [(-2132663989248,0,0),(2198805858278,0,1),(-1221334436694,0,2),(771902117520,1,0),(-2062370507926,1,1),(1887319440138,1,2),(1129235625600,2,0),(2135655824147,2,1),(-2912278436277,2,2),(2558537474808,3,0),(-1458744450776,3,1)],
    [(-1773201276288,0,0),(1818094065330,0,1),(-1012807810370,0,2),(659328526128,1,0),(-1703959982594,1,1),(1557253081694,1,2),(912462862944,2,0),(1774258368505,2,1),(-2376361210351,2,2),(2104281850408,3,0),(-1213121427048,3,1)],
    [(-48060475008,0,0),(37694712594,0,1),(-24325732642,0,2),(9205577136,1,0),(-24296259106,1,1),(43681300030,1,2),(30474848256,2,0),(52795444457,2,1),(-87158300207,2,2),(74592051176,3,0),(-58402434120,3,1)],
    [(-199911297664,0,0),(206545236990,0,1),(-116635330286,0,2),(77718450000,1,0),(-194552860654,1,1),(178296555442,1,2),(107129724192,2,0),(198962053247,2,1),(-270548162201,2,2),(228511265048,3,0),(-134143486872,3,1)],
    [(-215526307776,0,0),(227933916322,0,1),(-112709278738,0,2),(81241531248,1,0),(-212700039858,1,1),(177218339182,1,2),(127015048656,2,0),(208414650945,2,1),(-287279555759,2,2),(248204107016,3,0),(-146666181208,3,1)],
    [(-158873262912,0,0),(167003373170,0,1),(-86390949026,0,2),(54848965872,1,0),(-155984163906,1,1),(136877849054,1,2),(102532908240,2,0),(158748280521,2,1),(-222276796519,2,2),(188209043656,3,0),(-110444694488,3,1)],
    [(-576733894464,0,0),(601293594294,0,1),(-336716689798,0,2),(186873351120,1,0),(-563192853094,1,1),(523283773690,1,2),(358432857072,2,0),(589623127211,2,1),(-811516963493,2,2),(712550829656,3,0),(-403373269704,3,1)],
    [(398189039040,0,0),(-412630913562,0,1),(233471021386,0,2),(-149390828976,1,0),(380422765930,1,1),(-350580262966,1,2),(-196872894864,2,0),(-376162623485,2,1),(510360176051,2,2),(-475358200808,3,0),(277144274808,3,1)],
    [],
    [(37560095040,0,0),(-38879769278,0,1),(20235910974,0,2),(-14492637072,1,0),(37030796638,1,1),(-29748288162,1,2),(-26570460816,2,0),(-34276116983,2,1),(42828472617,2,2),(-39598613976,3,0),(22207957832,3,1)],
    [(276304320,0,0),(-286452122,0,1),(157241562,0,2),(-102511536,1,0),(269002810,1,1),(-236478534,1,2),(-155126832,2,0),(-275441717,2,1),(348895083,2,2),(-322657416,3,0),(187690712,3,1)],
    [],
    [],
    []]

lemma step3 : Step (op R) 2 T3 :=
  advance step2 T3 free3 Z3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T4 : Transfer 4 3 := readTransfer [
    [288,-672,-544],
    [-16,116,20],
    [2,-1,-9],
    [6,-15,-7],
    [144,-288,-288],
    [-8,40,40],
    [1,-8,-8],
    [3,0,0],
    [0,-96,32],
    [0,96,0],
    [0,0,-8],
    [0,0,8]]

def free4 : Fin 3 → Coords 4 := ![(1,3),(2,1),(2,3)]

def Z4 : Coords 4 → Comb 4 5 := readComb [
    [(-9524101495074,0,0),(4992098422060,0,1),(-1242719499211,0,2),(3386184434324,0,3),(9324086756544,1,0),(-5602307001600,1,1),(1421023514280,1,2),(-3365023962000,1,3),(-583340647344,2,1)],
    [(10940949258,0,0),(3213665732,0,1),(-803416433,0,2),(-4497720020,0,3),(-10607514028,1,0),(-2918614936,1,1),(729653734,1,2),(4449379848,1,3)],
    [(-361488306,0,0),(5435021804,0,1),(-1358755451,0,2),(-758282492,0,3),(424256444,1,0),(-5643401416,1,1),(1410850354,1,2),(701737944,1,3)],
    [(-2244546234,0,0),(413511196,0,1),(-103377799,0,2),(1054334228,0,3),(2200845484,1,0),(-575324648,1,1),(143831162,1,2),(-1044852168,1,3)],
    [(-261282301914,0,0),(833393379356,0,1),(-152644728647,0,2),(260494207156,0,3),(219626412084,1,0),(-869683724952,1,1),(156854300934,1,2),(-274219887192,1,3),(60124538112,2,1)],
    [(-1264217670,0,0),(-2055549532,0,1),(513887383,0,2),(403912972,0,3),(1187921180,1,0),(2032131128,1,1),(-508032782,1,2),(-322542408,1,3)],
    [(-324850482,0,0),(180032300,0,1),(-45008075,0,2),(150295012,0,3),(303814868,1,0),(-189866584,1,1),(47466646,1,2),(-152051160,1,3)],
    [],
    [(-3780705865830,0,0),(3198857452036,0,1),(-825245187097,0,2),(556628790764,0,3),(3791276031024,1,0),(-3215241366816,1,1),(869350509168,1,2),(-515562223152,1,3),(-653633305872,2,1)],
    [],
    [(-114,0,0),(228,0,1),(-57,0,2),(118,1,0),(-236,1,1),(59,1,2)],
    []]

lemma step4 : Step (op R) 3 T4 :=
  advance step3 T4 free4 Z4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T5 : Transfer 3 2 := readTransfer [
    [16,-32],
    [2,-7],
    [6,-9],
    [8,-16],
    [1,-8],
    [3,0],
    [0,0],
    [0,-6],
    [0,6]]

def free5 : Fin 2 → Coords 3 := ![(1,2),(2,2)]

def Z5 : Coords 3 → Comb 4 4 := readComb [
    [(4805070260,0,0),(44242673220,0,1),(-330366800160,0,2),(-4884335988,1,0),(-47916283968,1,1),(349390304928,1,2),(-1455025845,2,0)],
    [(1756315,0,0),(14212500,0,1),(-139209360,0,2),(-1868706,1,0),(-15532776,1,1),(144831456,1,2)],
    [(1023599,0,0),(10434084,0,1),(-63925584,0,2),(-1099482,1,0),(-11233032,1,1),(68461152,1,2)],
    [(1146688789,0,0),(6374598084,0,1),(-34096119984,0,2),(-1220381130,1,0),(-6758070840,1,1),(34653264480,1,2),(149968560,2,0)],
    [(217177,0,0),(2168532,0,1),(-13925232,0,2),(-226482,1,0),(-2305272,1,1),(14171232,1,2)],
    [],
    [(1308749903,0,0),(11589248628,0,1),(-132426542448,0,2),(-962331954,1,0),(-11920442544,1,1),(137374873344,1,2),(-1630356735,2,0)],
    [(57,0,0),(456,0,1),(-4560,0,2),(-59,1,0),(-472,1,1),(4720,1,2)],
    []]

lemma step5 : Step (op R) 4 T5 :=
  advance step4 T5 free5 Z5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T6 : Transfer 2 1 := readTransfer [
    [4],
    [2],
    [2],
    [1],
    [0],
    [0]]

def free6 : Fin 1 → Coords 2 := ![(1,1)]

def Z6 : Coords 2 → Comb 4 3 := readComb [
    [(176433,0,0),(-1343112,0,1),(-158692,1,0),(1532976,1,1),(-234871,2,0)],
    [(191,0,0),(-1528,0,1),(-218,1,0),(1744,1,1)],
    [(126,0,0),(-137,1,0),(34,2,0)],
    [],
    [(159294,0,0),(-1603296,0,1),(-101890,1,0),(1659552,1,1),(-263173,2,0)],
    [(57,0,0),(-456,0,1),(-59,1,0),(472,1,1)]]

lemma step6 : Step (op R) 5 T6 :=
  advance step5 T6 free6 Z6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T7 : Transfer 1 0 := readTransfer []

def free7 : Fin 0 → Coords 1 := ![]

def Z7 : Coords 1 → Comb 4 2 := readComb [
    [(96,0,0),(370,1,0),(-2639,2,0)],
    [(126,0,0),(-137,1,0),(34,2,0)],
    [(-462,0,0),(1186,1,0),(-2957,2,0)]]

lemma step7 : Step (op R) 6 T7 :=
  advance step6 T7 free7 Z7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : Profile (op R) [1,3,5,4,3,2,1,0] := by
  intro i
  change Fin 8 at i
  fin_cases i
  · exact degree_zero _
  · exact degree_one _
  · exact step2.dim
  · exact step3.dim
  · exact step4.dim
  · exact step5.dim
  · exact step6.dim
  · exact step7.dim

lemma kernel : Module.finrank ℂ (opKerQ (op R)) = 5 := step2.dimK

lemma cubic : Module.finrank ℂ (GroundSpace1DOpenQ (op R) 3) = 4 := step3.dim

lemma survives : IsFF1DOpenQ (op R) 6 := step6.ff (by decide)

lemma dies : ¬ IsFF1DOpenQ (op R) 7 := step7.dies

end Smooth

namespace EightD

def R : Rows 4 := readRows [
    [-1,0,0,0,0,0,-1,0,1],
    [-2,0,0,0,0,2,1,0,-1],
    [1,-5,0,0,4,0,-1,0,1],
    [3,-4,0,0,-4,2,-3,4,0]]

lemma step1 : Step (op R) 0 start := first _

def T2 : Transfer 3 5 := readTransfer [
    [0,0,0,36,0],
    [1,0,0,0,0],
    [0,0,0,-36,12],
    [0,4,0,44,-4],
    [0,5,0,37,-5],
    [0,9,0,0,0],
    [0,0,1,0,0],
    [0,0,0,54,0],
    [0,0,0,0,12]]

def free2 : Fin 5 → Coords 3 := ![(0,1),(1,2),(2,0),(2,1),(2,2)]

def Z2 : Coords 3 → Comb 4 1 := readComb [
    [(-1,0,0),(-1,1,0)],
    [],
    [(-2,0,0),(1,1,0)],
    [(4,0,0),(-8,1,0),(-3,2,0),(-3,3,0)],
    [(11,0,0),(-22,1,0),(12,2,0),(-15,3,0)],
    [],
    [],
    [],
    []]

lemma step2 : Step (op R) 1 T2 :=
  advance step1 T2 free2 Z2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T3 : Transfer 5 5 := readTransfer [
    [0,0,0,54,0],
    [1,0,0,0,0],
    [0,0,4,-72,0],
    [0,0,0,2,0],
    [0,0,0,3,1],
    [0,0,0,108,0],
    [0,0,0,7,1],
    [0,0,3,126,0],
    [0,0,0,4,0],
    [0,0,0,15,1],
    [0,1,0,0,0],
    [0,0,0,-6,2],
    [0,0,4,0,0],
    [0,0,0,3,0],
    [0,0,0,0,2]]

def free3 : Fin 5 → Coords 5 := ![(0,1),(2,0),(2,2),(2,3),(2,4)]

def Z3 : Coords 5 → Comb 4 3 := readComb [
    [(5,0,0),(-14,0,1),(5,1,0),(-4,1,1)],
    [],
    [(-28,0,0),(8,0,1),(5,1,0),(-4,1,1)],
    [(-5,0,0),(-8,0,1),(-5,1,0),(4,1,1)],
    [(-5,0,0),(-8,0,1),(-33,0,2),(-5,1,0),(4,1,1)],
    [(105,0,0),(-84,0,1),(45,1,0),(-2,1,1),(-60,2,0),(14,2,1),(-34,3,1)],
    [(1625,0,0),(-1282,0,1),(905,1,0),(-74,1,1),(-720,2,0),(520,2,1),(-198,2,2),(-650,3,1)],
    [(475,0,0),(-380,0,1),(202,1,0),(-8,1,1),(-372,2,0),(144,2,1),(33,3,0),(-180,3,1)],
    [(65,0,0),(-52,0,1),(20,1,0),(4,1,1),(-45,2,0),(16,2,1),(-20,3,1)],
    [(589,0,0),(-458,0,1),(265,1,0),(-2,1,1),(-324,2,0),(168,2,1),(-66,2,2),(-210,3,1)],
    [],
    [(3,0,0),(-4,0,1),(3,1,0),(2,1,1)],
    [],
    [],
    []]

lemma step3 : Step (op R) 2 T3 :=
  advance step2 T3 free3 Z3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T4 : Transfer 5 4 := readTransfer [
    [0,0,0,2],
    [0,4,0,0],
    [0,0,1,0],
    [0,0,0,0],
    [0,0,0,2],
    [0,0,0,4],
    [0,3,0,0],
    [0,0,1,0],
    [0,0,0,0],
    [0,0,0,4],
    [1,0,0,0],
    [0,4,0,0],
    [0,0,2,0],
    [0,0,0,0],
    [0,0,0,3]]

def free4 : Fin 4 → Coords 5 := ![(2,0),(2,1),(2,2),(2,4)]

def Z4 : Coords 5 → Comb 4 5 := readComb [
    [(-1,0,0),(-99,0,1),(-126,0,3),(66,0,4),(-1,1,0)],
    [(-14,0,0),(216,0,3),(-3,1,0)],
    [(4,0,0),(-11,0,2),(-288,0,3),(4,1,0)],
    [(1,0,0),(-72,0,3),(1,1,0)],
    [(-1,0,0),(72,0,3),(-66,0,4),(-1,1,0)],
    [(-1714,0,0),(-891,0,1),(37476,0,3),(2376,0,4),(-570,1,0),(1144,2,0),(-891,2,1),(-3564,2,4)],
    [(-139,0,0),(3672,0,3),(-62,1,0),(44,2,0),(11,3,0)],
    [(-284,0,0),(7776,0,3),(-108,1,0),(176,2,0),(-33,2,2)],
    [(-17,0,0),(432,0,3),(-6,1,0),(11,2,0)],
    [(-81,0,0),(1872,0,3),(66,0,4),(-26,1,0),(55,2,0),(-198,2,4)],
    [],
    [],
    [],
    [(5,0,0),(-162,0,3),(5,1,0)],
    []]

lemma step4 : Step (op R) 3 T4 :=
  advance step3 T4 free4 Z4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T5 : Transfer 4 3 := readTransfer [
    [4,0,0],
    [0,1,0],
    [0,0,2],
    [0,0,0],
    [3,0,0],
    [0,1,0],
    [0,0,4],
    [0,0,0],
    [4,0,0],
    [0,2,0],
    [0,0,3],
    [0,0,0]]

def free5 : Fin 3 → Coords 4 := ![(2,0),(2,1),(2,2)]

def Z5 : Coords 4 → Comb 4 5 := readComb [
    [(-14,0,0),(8,0,4),(-3,1,0)],
    [(-1,0,1)],
    [(-1,0,2)],
    [(3,0,0),(-8,0,4),(3,1,0)],
    [(-139,0,0),(136,0,4),(-62,1,0),(44,2,0),(11,3,0)],
    [(-1,2,1)],
    [(1,0,2),(-3,2,2)],
    [(-17,0,0),(16,0,4),(-6,1,0),(11,2,0)],
    [],
    [],
    [],
    [(5,0,0),(-6,0,4),(5,1,0)]]

lemma step5 : Step (op R) 4 T5 :=
  advance step4 T5 free5 Z5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T6 : Transfer 3 2 := readTransfer [
    [1,0],
    [0,2],
    [0,0],
    [1,0],
    [0,4],
    [0,0],
    [2,0],
    [0,3],
    [0,0]]

def free6 : Fin 2 → Coords 3 := ![(2,0),(2,1)]

def Z6 : Coords 3 → Comb 4 4 := readComb [
    [(-1,0,0)],
    [(-1,0,1)],
    [(-5,0,2),(3,1,2)],
    [(-1,2,0)],
    [(1,0,1),(-3,2,1)],
    [(-1,0,2),(-6,1,2),(11,2,2)],
    [],
    [],
    [(-1,0,2),(5,1,2)]]

lemma step6 : Step (op R) 5 T6 :=
  advance step5 T6 free6 Z6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T7 : Transfer 2 1 := readTransfer [
    [2],
    [0],
    [4],
    [0],
    [3],
    [0]]

def free7 : Fin 1 → Coords 2 := ![(2,0)]

def Z7 : Coords 2 → Comb 4 3 := readComb [
    [(-1,0,0)],
    [(-5,0,1),(3,1,1)],
    [(1,0,0),(-3,2,0)],
    [(-1,0,1),(-6,1,1),(11,2,1)],
    [],
    [(-1,0,1),(5,1,1)]]

lemma step7 : Step (op R) 6 T7 :=
  advance step6 T7 free7 Z7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T8 : Transfer 1 0 := readTransfer []

def free8 : Fin 0 → Coords 1 := ![]

def Z8 : Coords 1 → Comb 4 2 := readComb [
    [(-5,0,0),(3,1,0)],
    [(-1,0,0),(-6,1,0),(11,2,0)],
    [(-1,0,0),(5,1,0)]]

lemma step8 : Step (op R) 7 T8 :=
  advance step7 T8 free8 Z8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : Profile (op R) [1,3,5,5,4,3,2,1,0] := by
  intro i
  change Fin 9 at i
  fin_cases i
  · exact degree_zero _
  · exact degree_one _
  · exact step2.dim
  · exact step3.dim
  · exact step4.dim
  · exact step5.dim
  · exact step6.dim
  · exact step7.dim
  · exact step8.dim

lemma kernel : Module.finrank ℂ (opKerQ (op R)) = 5 := step2.dimK

lemma cubic : Module.finrank ℂ (GroundSpace1DOpenQ (op R) 3) = 5 := step3.dim

lemma survives : IsFF1DOpenQ (op R) 7 := step7.ff (by decide)

lemma dies : ¬ IsFF1DOpenQ (op R) 8 := step8.dies

end EightD

end QCert
open QRecord

theorem qutrit_rank_four_g3_four_1d_open_lower_seven :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4 ∧
      IsFF1DOpenQ h 6 ∧ ¬ IsFF1DOpenQ h 7 := by
  open QCert QCert.Smooth in
    exact ⟨op R,psd R,kernel,cubic,survives,dies⟩

theorem qutrit_rank_four_g3_five_1d_open_lower_eight :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 5 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8 := by
  open QCert QCert.EightD in
    exact ⟨op R,psd R,kernel,cubic,survives,dies⟩

theorem qutrit_rank_four_g3_four_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4 →
      IsFF1DOpenQ h 7 → ∀ L, IsFF1DOpenQ h L) ∧ CubicExample 4 6 :=
  ⟨qutrit_dimK_five_g3_four_1d_open_cutoff_upper,qutrit_rank_four_g3_four_1d_open_lower_seven⟩

theorem qutrit_rank_four_g3_five_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 5 →
      IsFF1DOpenQ h 8 → ∀ L, IsFF1DOpenQ h L) ∧ CubicExample 5 7 :=
  ⟨qutrit_dimK_five_g3_five_1d_open_cutoff_upper,qutrit_rank_four_g3_five_1d_open_lower_eight⟩

namespace QRecord

lemma least_four : IsLeast (CubicTest 4) 7 :=
  least_of_witness (k := 4) (n := 6) (test_of_cubic 4)
    qutrit_rank_four_g3_four_1d_open_lower_seven

lemma least_five : IsLeast (CubicTest 5) 8 :=
  least_of_witness (k := 5) (n := 7) (test_of_cubic 5)
    qutrit_rank_four_g3_five_1d_open_lower_eight

lemma sharp_low {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 6) :
    IsLeast (CubicTest k) (min 8 (k+3)) := by
  interval_cases k
  · exact least_three
  · exact least_four
  · exact least_five
  · exact least_six

theorem all_iff {k n : ℕ} : n ∈ CubicTest k ↔ k < 3 ∨ 7 ≤ k ∨ min 8 (k+3) ≤ n := by
  constructor
  · intro h
    by_cases hk : 3 ≤ k ∧ k ≤ 6
    · exact Or.inr (Or.inr ((sharp_low hk.1 hk.2).2 h))
    · omega
  · intro hd h hk hg hf
    by_contra hn
    have hr := QBoundary.finite_cubic_range hk hn
    rw [hg] at hr
    exact hn (test_of_cubic k h hk hg (isFF1DOpenQ_mono (by omega) hf))

end QRecord

theorem qutrit_rank_four_cubic_strata_exact :
    IsLeast (CubicTest 3) 6 ∧ IsLeast (CubicTest 4) 7 ∧
    IsLeast (CubicTest 5) 8 ∧ IsLeast (CubicTest 6) 8 ∧
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) → ∀ L, IsFF1DOpenQ h L) :=
  ⟨least_three,least_four,least_five,least_six,qutrit_dimK_five_g3_ge_seven_ff⟩

end PU2
