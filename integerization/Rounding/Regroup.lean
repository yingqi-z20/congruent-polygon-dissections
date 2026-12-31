module

public import Rounding.RegroupFlux
public import Rounding.Trip

@[expose] public section

/-! Averaging commutes with the finite regrouping. At most one path
per lattice site and kind contributes, and its signed multiplicity at
the testing edge is bounded by the length of that path. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I : Type} [Fintype I] {d B m : ℕ} {G : Graph V E}

theorem moved_regroup_sum (A : Atlas G d B) (c : V) (kind : E → I)
    (T : Grid d → I → List (E × Bool)) (z : E → ℝ)
    (S : Finset (Grid d)) (w : Grid d → ℝ) (a : E)
    (X : Finset (Grid d)) (hx : ∀ x i, net (T x i) a ≠ 0 → x ∈ X) :
    (∑ t ∈ S, w t * moved z (G.transport (A.π c) kind T t) a) =
      ∑ p ∈ X ×ˢ (Finset.univ : Finset I),
        (∑ t ∈ S, w t * G.flux (A.π c) kind z (p.1+t) p.2) * net (T p.1 p.2) a := by
  simp only [fun t => moved_regroup A c kind T z t a X hx,Finset.mul_sum,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem regroup (A : Atlas G d B) (c : V) (kind : E → I)
    (T : Grid d → I → List (E × Bool))
    (hlen : ∀ x i, (T x i).length ≤ m)
    (hloc : ∀ x i a, net (T x i) a ≠ 0 → x ∈ box (A.π c (G.src a)) (B*m))
    (z : E → ℝ) (S : Finset (Grid d)) (w : Grid d → ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hflux : ∀ x i, |∑ t ∈ S, w t * G.flux (A.π c) kind z (x+t) i| ≤ η)
    (a : E) :
    |∑ t ∈ S, w t * moved z (G.transport (A.π c) kind T t) a| ≤
      liftCost d B m (Fintype.card I) * η := by
  let X := box (A.π c (G.src a)) (B*m)
  have hx (x i) (h : net (T x i) a ≠ 0) : x ∈ X := hloc x i a h
  rw [moved_regroup_sum A c kind T z S w a X hx]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (η * m) ?_).trans ?_
  · rintro ⟨x,i⟩ _
    rw [abs_mul]
    have hm : |net (T x i) a| ≤ (m:ℝ) := (abs_net_le _ _).trans
      (Nat.cast_le.mpr ((uses_le_length _ _).trans (hlen x i)))
    exact mul_le_mul (hflux x i) hm (abs_nonneg _) hη
  · exact le_of_eq (by
      unfold X
      rw [nsmul_eq_mul,Finset.card_product,Finset.card_univ,card_box,Nat.cast_mul,
        liftCost,vol]
      ring)

end Rounding.Graph
