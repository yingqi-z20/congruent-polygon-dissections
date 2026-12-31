module

public import Poly.DiameterWeights
public import Poly.LineBalance
public import Poly.TipFrame
public import Poly.TipSwap
public import Poly.OrbitSum

@[expose] public section

/-! Valuations of the endpoint data. We use the sum over all directions
in a circle, including both directions of each supporting line. -/

noncomputable section
namespace Poly.Diam
open Hepta Set Complex Function
open scoped ComplexConjugate
variable {n k : ℕ} {P T : Set ℂ} {d : ℂ}

def opposite (P : Set ℂ) := Neg.neg '' P

theorem region_opp (hp : Region P) : Region (opposite P) := hp.image (IsometryEquiv.neg ℂ)

theorem shift_region (hp : Region P) (s : ℂ) : Region (shift s P) :=
  hp.image (IsometryEquiv.addLeft s)

@[simp] theorem opposite_opposite (P : Set ℂ) : opposite (opposite P) = P := by
  simp only [opposite, image_image, neg_neg]
  exact image_id _

theorem opposite_shift (s : ℂ) (P : Set ℂ) : opposite (shift s P) = shift (-s) (opposite P) := by
  simp only [opposite, shift, image_image, neg_add]

/-- A weight evaluated against the endpoints in a fixed direction. -/
def ev (d : ℂ) (w : ℂ → ℂ) (P : Set ℂ) := ∑ᶠ z : ℂ, tip P z d • w z

theorem finite_ev (hp : Region P) (hd : d ≠ 0) (w : ℂ → ℂ) :
    HasFiniteSupport (fun z => tip P z d • w z) := (hp.finite_tip hd).smul_left w

theorem ev_sub (hp : Region P) (hd : d ≠ 0) (w v : ℂ → ℂ) :
    ev d (fun z => w z - v z) P = ev d w P - ev d v P := by
  simp only [ev, zsmul_sub, finsum_sub_distrib (finite_ev hp hd w) (finite_ev hp hd v)]

theorem ev_shift (d : ℂ) (w : ℂ → ℂ) (s : ℂ) (P : Set ℂ) :
    ev d w (shift s P) = ev d (fun z => w (z+s)) P := by
  unfold ev
  rw [← finsum_comp_equiv (Equiv.addRight s)]
  simp only [Equiv.coe_addRight, tip_shift, add_sub_cancel_right]

theorem ev_neg_dir (d : ℂ) (w : ℂ → ℂ) (P : Set ℂ) : ev (-d) w P = ev d w P := by
  simp only [ev, tip, neg_neg, add_comm]

theorem ev_turn (d : ℂ) (w : ℂ → ℂ) (u : Circle) (P : Set ℂ) :
    ev ((u : ℂ)*d) w (turn u P) = ev d (fun z => w ((u : ℂ)*z)) P := by
  unfold ev
  rw [← finsum_comp_equiv (rotation u).toEquiv]
  have hr (x : ℂ) : (rotation u).toEquiv x = u*x := rfl
  simp only [hr, tip_turn,
    mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]

theorem ev_opp (d : ℂ) (w : ℂ → ℂ) (P : Set ℂ) :
    ev d w (opposite P) = ev d (fun z => w (-z)) P := by
  have he := ev_turn d w (-1) P
  have ho : turn (-1) P = opposite P := by simp [opposite, turn]
  rw [ho] at he
  simpa only [Circle.coe_neg, Circle.coe_one, neg_one_mul, ev_neg_dir] using he

theorem ev_finite_angle (hp : Region P) (hd : d ≠ 0) (w : ℂ → ℂ → ℂ) :
    HasFiniteSupport (fun y : Circle => ev ((y : ℂ)*d) (w ((y : ℂ)*d)) P) := by
  apply (tip_finite_angle hp hd).subset
  intro y hy hz
  apply hy
  change (fun z => tip P z ((y : ℂ)*d)) = 0 at hz
  have h (z) : tip P z ((y : ℂ)*d) = 0 := congrFun hz _
  simp only [ev, h, zero_smul, finsum_zero]

/-- The two properties of a valuation needed for the symmetrised equation. -/
structure Stable (V : Set ℂ → ℂ) : Prop where
  add : ∀ {m : ℕ} {S : Set ℂ} {A : Fin m → Set ℂ}, Tiling S A →
    (∀ i, Region (A i)) → (∑ i, V (A i)) = V S
  shift : ∀ {P : Set ℂ} {s : ℂ}, Region P → Intg s → V (Hepta.shift s P) = V P

theorem ev_add {A : Fin k → Set ℂ} (hd : d ≠ 0) (w : ℂ → ℂ)
    (hc : Tiling T A) (hp : ∀ i, Region (A i)) :
    (∑ i, ev d w (A i)) = ev d w T := by
  unfold ev
  rw [← finsum_sum_comm Finset.univ (fun z i => tip (A i) z d • w z)
    (fun i _ => finite_ev (hp i) hd w)]
  apply finsum_congr
  intro z
  rw [← Finset.sum_smul, sum_tip A hp hc.apart hc.cover z hd]

theorem ev_stable (hd : d ≠ 0) (w : ℂ → ℂ)
    (hw : ∀ s, Intg s → ∀ a b, height d a = height d b →
      w (a+s) - w a = w (b+s) - w b) : Stable (ev d w) := by
  refine ⟨fun h p => ev_add hd w h p, ?_⟩
  intro P s hp hs
  rw [ev_shift, ← sub_eq_zero, ← ev_sub hp hd]
  exact tip_weighted_sum hp hd _ (hw s hs)

end Poly.Diam
