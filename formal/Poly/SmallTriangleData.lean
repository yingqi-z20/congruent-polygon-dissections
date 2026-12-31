module

public import Poly.SmallTriangleCheck

@[expose] public section

/-! Exact chamber versions of constructions by M. Patrakeev (Kvantik 5,
2016, p. 7), A. Garkavy and P. Guzenko (Kvantik 8, 2020, p. 28).
The reference redrawings are triangle-5-patrakeev, triangle-10-garkavy and
triangle-15-guzenko in dtq1997/polygon-dissection. Rotate the illustrated
triangle by -90 degrees to put its top vertex at 1. All translations below
are in units (ω-1)/5 and (ω²-1)/5. No rounded coordinates enter the checks.
See 小三角形等分.md for the conversion and the scope of the results. -/

noncomputable section
namespace Poly.SmallTriangle

/-- One half consists of two whole unit triangles and three alternating
chambers of a third triangle. The relative placement is a glide reflection. -/
def patrakeevGarkavy : Pattern 5 15 where
  part := ![
    (⟨false,1,1⟩,false,0), (⟨false,1,1⟩,false,1), (⟨false,1,1⟩,false,2),
    (⟨false,3,1⟩,false,0), (⟨false,3,1⟩,false,1), (⟨false,3,1⟩,false,2),
    (⟨false,3,1⟩,true,0),  (⟨false,3,1⟩,true,1),  (⟨false,3,1⟩,true,2),
    (⟨true,2,1⟩,false,0),  (⟨true,2,1⟩,false,1),  (⟨true,2,1⟩,false,2),
    (⟨true,2,1⟩,true,0),   (⟨true,2,1⟩,true,1),   (⟨true,2,1⟩,true,2)]
  pair := ⟨(true,2),1,0⟩
  outer := ![⟨(false,0),0,0⟩, ⟨(true,0),0,0⟩, ⟨(false,0),-1,0⟩,
    ⟨(false,2),0,0⟩, ⟨(false,1),0,-1⟩]

/-- One half has five small triangles. Applying the relative motion adds
the other five chambers of Guzenko's ten-chamber prototype. -/
def guzenko : Pattern 15 5 where
  part := ![
    (⟨false,4,0⟩,true,0), (⟨false,4,0⟩,true,1), (⟨false,4,0⟩,true,2),
    (⟨true,3,0⟩,false,1), (⟨true,3,0⟩,true,0)]
  pair := ⟨(true,2),-1,0⟩
  outer := ![
    ⟨(false,0),0,0⟩, ⟨(true,1),0,0⟩,  ⟨(true,1),1,1⟩,
    ⟨(true,0),0,-1⟩, ⟨(true,2),-1,1⟩, ⟨(true,1),1,0⟩,
    ⟨(true,0),0,0⟩,  ⟨(true,2),-2,1⟩, ⟨(true,2),-2,2⟩,
    ⟨(true,0),0,-2⟩, ⟨(true,0),1,-2⟩, ⟨(true,1),2,0⟩,
    ⟨(false,1),0,0⟩, ⟨(false,2),0,0⟩, ⟨(true,2),0,0⟩]

theorem check_first : patrakeevGarkavy.Checks 5 := by decide +kernel

theorem check_second : guzenko.Checks 5 := by decide +kernel

theorem five_ten : Realizes 5 5 30 (patrakeevGarkavy.whole 5) ∧
    Realizes 5 10 15 (patrakeevGarkavy.half 5) :=
  patrakeevGarkavy.verify (by decide) (by decide) check_first

theorem fifteen_thirty : Realizes 5 15 10 (guzenko.whole 5) ∧
    Realizes 5 30 5 (guzenko.half 5) :=
  guzenko.verify (by decide) (by decide) check_second

end Poly.SmallTriangle
