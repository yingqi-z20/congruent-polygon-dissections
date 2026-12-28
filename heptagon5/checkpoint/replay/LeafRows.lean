/- Independent audit of an existing endRay leaf of Dual06Part0018.
   The displayed data are checked against the original sector clauses.
   The columns of each row are the coefficients of 1,c,x,y,e in this order.
   Run in formal/ with lake env lean ../checkpoint/replay/LeafRows.lean.
   No module in the proof library imports this audit. -/
import Hepta.Dual06Part0018
namespace Hepta.Offset.Dual.ReviewInputs
open S6
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def inputs : List Sign :=
  [(a841.select 4).lo,(a841.select 1).hi,(a841.select 3).hi,
   (a1355.select 6).lo,(a1355.select 5).hi]

def code : ℕ :=
  1265491711099044678199455785657506026741094505475882837095131111427

def data : List Chord := inputs.map (Sign.bound .first)

def row (r : Row) : List ℤ := [r.a,r.c,r.x,r.y,r.e]
def values := data.map fun d => [row d.a,row d.b]

/-- Pairs of left and right endpoint rows, in proof list order. -/
def endpointRows : List (List (List ℤ)) :=
  [[[2324528607232,39945528836096,-12126921912320,-67764135755776,0],
   [3253671596032,38107998375936,-6049132982272,-70166863765504,0]],
   [[-2236577787904,-14964368355328,0,0,-40502510641152],
   [-2236577787904,-14964368355328,0,0,-40502510641152]],
   [[-3373649604608,-36903684829184,33842740195328,39964629463040,0],
   [-4302792593408,-36903684829184,33842740195328,39964629463040,0]],
   [[2324528607232,-32058865389568,-6049132982272,70166863765504,0],
   [3253671596032,-27818606919680,-12126921912320,67764135755776,0]],
   [[-4302792593408,-36903684829184,3060944633856,-70746425024512,0],
   [-3373649604608,-36903684829184,3060944633856,-70746425024512,0]]]

theorem endpoint_readback : values = endpointRows := by
  decide +kernel

def edited : Ray :=
  [⟨0,4294967294,4201264413⟩, ⟨2,2069718246,1906803988⟩, ⟨3,0,0⟩]

def coeffs (q : Quad) := [row q.l, row q.m, row q.r]

def originalRows : List (List ℤ) :=
  [[9902921705441769820160,2778893332480,-12491231629312,36686877147136,0],
   [25560408360992963678208,-1260304842439196069888,2129171107159549267968,391438637893004034048,0],
   [15960227935814559490048,45747076059136,-13801624133632,-47271799005184,0]]

def changedRows : List (List ℤ) :=
  [[3001270199760948592640,95184510056970688552960,17960203886601629892608,-208329223982950820962304,0],
   [8401915545427121713152,184746012182227003211776,57647175060832450842624,-427139199390485892194304,0],
   [5464952611350916698112,89733684023298562379776,39117464841375415881728,-218584832870764161605632,0]]

theorem original_readback : coeffs (sum data (unpack code)) = originalRows := by
  decide +kernel

theorem changed_readback : coeffs (sum data edited) = changedRows := by
  decide +kernel

def bounds (q : Quad) := [q.l.floor, q.m.floor, q.r.floor]

theorem original_bounds : bounds (sum data (unpack code)) =
    [990292164387080708694016, 2170120604832957994598400, 1596022781832287133188096] := by
  decide +kernel

theorem changed_bounds : bounds (sum data edited) =
    [-36013851252405604244914176, -74655831096760742557728768, -38568799569892839065157632] := by
  decide +kernel

theorem test_both :
    (Tree.endRay (s:=6) (unpack code)).check .first inputs = true ∧
    (Tree.endRay (s:=6) edited).check .first inputs = false := by
  decide +kernel

theorem original_closes : Closed 6 .first inputs :=
  Tree.sound (stop code) test_both.1

#print axioms endpoint_readback
#print axioms original_readback
#print axioms changed_readback
#print axioms original_bounds
#print axioms changed_bounds
#print axioms test_both
#print axioms original_closes

end Hepta.Offset.Dual.ReviewInputs
