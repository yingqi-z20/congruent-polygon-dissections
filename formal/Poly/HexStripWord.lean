module

public import Poly.HexStripSection

@[expose] public section

/-! Interface for the odd-width octagon obstruction. -/

noncomputable section
namespace Poly.HexStrip.Rows

variable {k m : ℕ} {R : Rows 4 k m}

/-- The positive axis offset is reflected when the copy is reflected.
Wrapping around the half-turn reverses the actual lifted step. -/
def stepWord {G : Type} [Group G] (g : Dir → G) (i : Dir) (flip : Bool) (c : Dir) : G :=
  let d := if flip then -c else c
  if i.val + d.val < 4 then g (i+d) else (g (i+d))⁻¹

def pathWord {G : Type} [Group G] (g : Dir → G) (w : List Dir)
    (i : Dir) (flip rev : Bool) : G :=
  ((if rev then w.reverse else w).map (stepWord g i flip)).prod

def squareWord {G : Type} [Group G] (g : Dir → G) (N : ℕ) : Prop :=
  g 0 ^ N * g 1 ^ N * g 2 ^ N * g 3 ^ N = g 3 ^ N * g 2 ^ N * g 1 ^ N * g 0 ^ N

/-- Up to a central involution depending only on the sweep direction,
the two paths around a unit-width strip give the same product. -/
structure Relations {G : Type} [Group G] (g z : Dir → G) (w : List Dir) : Prop where
  central : ∀ i a, Commute (z i) a
  invol : ∀ i, z i * z i = 1
  swap : ∀ i f b, g i * pathWord g w i f b = z i * pathWord g w i f b * g i

/-- Every turn and endpoint is on a common grid, with no unsuppressed
subdivision vertices. The grid length of each leg is the same in all copies. -/
structure OddData (D : R.PerpData) where
  a : Fin m → ℕ
  apos : ∀ l, 0 < a l
  lengths : ∀ l, D.M * R.L l = (a l : ℝ)
  vertices : ∀ s l j, R.X (R.T.p (s,l)) j ∈ grid D.M
  hw : (D.M : ℝ) * R.w = D.H
  hwOdd : Odd D.H
  side : D.M % 4 = 2
  nonzero : ∀ l, R.offset l ≠ 0
  across : (∑ l, if R.offset l = 2 then a l else 0) % 4 = 2
  around : ((∑ l, if R.offset l = 1 then a l else 0) % 4 = 3 ∧
            (∑ l, if R.offset l = 3 then a l else 0) % 4 = 1) ∨
           ((∑ l, if R.offset l = 1 then a l else 0) % 4 = 1 ∧
            (∑ l, if R.offset l = 3 then a l else 0) % 4 = 3)
  counts : ∀ i, Even (R.pop i)

def OddData.word {D : R.PerpData} (O : OddData D) : List Dir :=
  (List.finRange m).flatMap fun l => List.replicate (O.a l) (R.offset l)

def Profile (w : List Dir) : Prop :=
  (∀ c ∈ w, c ≠ 0) ∧ w.count 2 % 4 = 2 ∧
    ((w.count 1 % 4 = 3 ∧ w.count 3 % 4 = 1) ∨ (w.count 1 % 4 = 1 ∧ w.count 3 % 4 = 3))

end Poly.HexStrip.Rows
