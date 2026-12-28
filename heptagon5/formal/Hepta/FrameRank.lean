module
public import Hepta.SymmetricProjection

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Matrix AddMonoidAlgebra

namespace Lat

variable {L : AddSubgroup ℂ} {K : Type*} [Field K]

def evaluate {G : Type*} [AddCommGroup G] (f : L →+ G) (χ : G → K) (h₀ : χ 0 = 1)
    (h : ∀ x y, χ (x+y) = χ x * χ y) : R L →+* K :=
  let g : Multiplicative L →* K :=
    ⟨⟨fun x => χ (f x.toAdd),by change χ (f 0) = 1; rw [map_zero,h₀]⟩,
      fun x y => by change χ (f (x.toAdd+y.toAdd)) = χ (f x.toAdd) * χ (f y.toAdd); rw [map_add,h]⟩
  liftNCRingHom (Int.castRingHom _) g (fun x y => Int.cast_commute x (g y))

@[simp] theorem eval_mon {G : Type*} [AddCommGroup G] (f : L →+ G) (χ : G → K)
    (h₀ : χ 0 = 1) (h : ∀ x y, χ (x+y) = χ x * χ y) (v : L) :
    evaluate f χ h₀ h (mon v) = χ (f v) := by
  rw [evaluate,mon,liftNCRingHom_single,map_one,one_mul]
  rfl

def frac (L : AddSubgroup ℂ) : R L →+* Frac := intoFrac.comp (inc L)

@[simp] theorem frac_mon (v : L) : frac L (mon v) = intoFrac (X v.val) := by simp [frac]

theorem specializes {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (R L)) (σ : R L →+* K) : nullity (M.map (frac L)) ≤ nullity (M.map σ) := by
  have h := Height.specialize_rank M (frac L) (intoFrac_inj.comp (injective L)) σ
  have h₁ := rank_nullity (M.map (frac L))
  have h₂ := rank_nullity (M.map σ)
  omega

end Lat

namespace Frame
variable {m : ℕ} (P : Frame m)

open Classical in
def matrix : Matrix (Deck m) (Deck m) (Lat.R P.lattice) := Matrix.of fun v w =>
  ∑ i, if P.move i v = w then Lat.mon (P.entry v i) else 0

variable [NeZero m]

def lower : Prop := 4*groups m ≤ nullity (P.matrix.map (Lat.frac P.lattice))

theorem matrix_apply {K : Type*} [Field K] (e : Lat.R P.lattice →+* K)
    (f : Deck m → K) (v) :
    (P.matrix.map e *ᵥ f) v = ∑ i, e (Lat.mon (P.entry v i)) * f (P.move i v) := by
  classical
  simp only [matrix,Matrix.map_apply,Matrix.of_apply,Matrix.mulVec,dotProduct,
    map_sum,apply_ite e,map_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem bound {K : Type*} [Field K] (h : P.lower) (e : Lat.R P.lattice →+* K) :
    4*groups m ≤ nullity (P.matrix.map e) :=
  Nat.le_trans h (Lat.specializes _ _)

end Frame
end Hepta

