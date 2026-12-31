module

public import Poly.HexPacking
public import Poly.Distinct

@[expose] public section

/-!
F. Kuyanov's regular hexagon dissections. The printed designs in Kvantik
2025, no. 5, p. 9, Figs. 6 and 7, and the designs in the dtq1997 atlas
are checked independently. Only the integer sites and motions are inputs.
-/

namespace Poly.HexPacking
open HexGrid

private def label (s : ℕ) (p : Site) : ℕ :=
  (p.1 + 3*(s:ℤ)).toNat * (6*s) + (p.2 + 3*(s:ℤ)).toNat

namespace Print5

def tile : Fin 30 → Site :=
  ![(-14,1), (-11,-2), (-11,4), (-10,-4), (-10,-1), (-10,8), (-5,-5), (-5,4), (-5,10), (-4,-4),
    (-4,5), (-4,11), (-4,14), (-2,-2), (-2,13), (-1,14), (1,13), (2,-10), (2,-4), (2,2),
    (2,11), (4,-8), (4,1), (4,4), (4,10), (5,5), (10,-11), (10,-2), (11,-10), (11,-7)]

def pose : Fin 5 → Pose :=
  ![⟨0,0,0⟩, ⟨11,0,0⟩, ⟨10,0,-1⟩, ⟨4,-1,1⟩, ⟨2,1,0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem fits : Fits 5 tile pose := by
  constructor
  · unfold valid
    decide +kernel
  · rintro ⟨i,j⟩
    revert i j
    unfold board valid
    decide +kernel
  · apply Distinct.injective (label 5)
    decide +kernel

theorem splits : Splits 6 5 :=
  fits.splits (by decide) (Fintype.card_fin _) (by rw [Fintype.card_fin]; decide)

end Print5

namespace Print7

def tile : Fin 42 → Site :=
  ![(-20,1), (-20,13), (-19,-1), (-19,11), (-19,14), (-17,4), (-16,2), (-16,17), (-13,-7),
    (-13,-4), (-13,5), (-11,13), (-11,19), (-8,13), (-8,19), (-7,-1), (-7,5), (-5,-14), (-5,4),
    (-5,7), (-5,13), (-4,-7), (-4,5), (-2,13), (-1,-7), (1,-17), (1,-5), (1,19), (2,-7),
    (2,14), (4,10), (4,13), (7,4), (7,13), (8,-7), (10,4), (11,-4), (13,-2), (14,-16), (14,-4),
    (14,5), (17,-1)]

def pose : Fin 7 → Pose :=
  ![⟨0,0,0⟩, ⟨4,-1,1⟩, ⟨2,0,0⟩, ⟨10,0,-1⟩, ⟨1,0,0⟩, ⟨2,1,0⟩, ⟨3,0,0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem fits : Fits 7 tile pose := by
  constructor
  · unfold valid
    decide +kernel
  · rintro ⟨i,j⟩
    revert i j
    unfold board valid
    decide +kernel
  · apply Distinct.injective (label 7)
    decide +kernel

theorem splits : Splits 6 7 :=
  fits.splits (by decide) (Fintype.card_fin _) (by rw [Fintype.card_fin]; decide)

end Print7

namespace Atlas5

def tile : Fin 30 → Site :=
  ![(-11,1), (-11,4), (-11,13), (-10,-1), (-10,8), (-7,-4), (-5,1), (-5,10), (-4,-4), (-4,5),
    (-4,8), (-4,14), (-2,-8), (-2,13), (1,4), (2,-13), (2,11), (4,-8), (4,1), (4,10), (5,-4),
    (5,-1), (5,5), (10,-14), (10,-11), (10,-5), (10,-2), (11,-13), (11,-7), (11,2)]

def pose : Fin 5 → Pose :=
  ![⟨0,0,0⟩, ⟨2,-1,1⟩, ⟨4,0,-1⟩, ⟨5,0,0⟩, ⟨10,1,0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem fits : Fits 5 tile pose := by
  constructor
  · unfold valid
    decide +kernel
  · rintro ⟨i,j⟩
    revert i j
    unfold board valid
    decide +kernel
  · apply Distinct.injective (label 5)
    decide +kernel

theorem splits : Splits 6 5 :=
  fits.splits (by decide) (Fintype.card_fin _) (by rw [Fintype.card_fin]; decide)

end Atlas5

namespace Atlas7

def tile : Fin 42 → Site :=
  ![(-20,10), (-20,19), (-19,-1), (-19,20), (-14,-5), (-14,-2), (-14,4), (-14,16), (-10,-10),
    (-8,-8), (-8,1), (-8,4), (-5,-14), (-5,-8), (-5,-5), (-5,13), (-4,-10), (-4,14), (-4,17),
    (1,-8), (1,-2), (1,19), (2,-4), (2,-1), (4,-17), (4,-2), (5,5), (5,14), (7,-14), (8,-16),
    (8,-13), (8,-7), (8,-4), (8,-1), (8,5), (10,4), (13,-17), (14,-16), (14,-7), (14,2),
    (14,5), (17,-4)]

def pose : Fin 7 → Pose :=
  ![⟨0,0,0⟩, ⟨8,0,0⟩, ⟨10,0,-1⟩, ⟨11,0,1⟩, ⟨1,-1,1⟩, ⟨0,1,-1⟩, ⟨6,0,0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem fits : Fits 7 tile pose := by
  constructor
  · unfold valid
    decide +kernel
  · rintro ⟨i,j⟩
    revert i j
    unfold board valid
    decide +kernel
  · apply Distinct.injective (label 7)
    decide +kernel

theorem splits : Splits 6 7 :=
  fits.splits (by decide) (Fintype.card_fin _) (by rw [Fintype.card_fin]; decide)

end Atlas7

end Poly.HexPacking
