module
public import Hepta.HighPeriod

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


theorem maximize (hx : x ∈ frame 7 1) (f : ℂ →ₗ[ℝ] ℝ) :
    ∃ p∈crown 7 1, f x≤f p := by
  by_contra! hn
  have hs : crown 7 1 ⊆ {z|f z<f x} := hn
  exact (lt_irrefl (f x)) (convexHull_min hs (convex_halfSpace_lt f.isLinear _) hx)

theorem chord_support (hx : x ∈ frame 7 1) (hy : y ∈ frame 7 1) :
    ∃ p∈crown 7 1, ∃ q∈crown 7 1, normSq (x-y) + normSq (p-q-(x-y)) ≤ normSq (p-q) := by
  let f := reCLM.toLinearMap.comp (LinearMap.mulRight ℝ (conj (x-y)))
  obtain ⟨p,hp,hm⟩ := maximize hx f
  obtain ⟨q,hq,hn⟩ := maximize hy (-f)
  simp only [LinearMap.neg_apply,neg_le_neg_iff] at hn
  have he : normSq (x-y) ≤ ((p-q)*conj (x-y)).re := by
    have ht := sub_le_sub hm hn
    rw [← f.map_sub,← f.map_sub] at ht
    change ((x-y)*conj (x-y)).re ≤ _ at ht
    rwa [mul_conj,ofReal_re] at ht
  refine ⟨p,hp,q,hq,?_⟩
  rw [normSq_sub (p-q)]
  linarith only [he]

def diagonal (ρ : ℂ) := ρ^18-1

variable (h : Compass ρ)
include h

theorem far_re {i : ℕ} (hi : i<7) :
    (ρ^18).re ≤ (ρ^(6*i)).re ∧ ((ρ^(6*i)).re ≤ (ρ^18).re → i=3 ∨ i=4) := by
  have ht : ∀ j : Fin 7, j.val=3 ∨ j.val=4 ∨ C 18+2 < C (6*j.val%42) := by decide +kernel
  rcases ht ⟨i,hi⟩ with he|he|he
  · change i=3 at he
    subst i
    exact ⟨le_rfl,fun _ => .inl rfl⟩
  · change i=4 at he
    subst i
    rw [h.reverse (6*4) 18 rfl,conj_re]
    exact ⟨le_rfl,fun _ => .inr rfl⟩
  have hc : (C 18:ℝ)+2 < C (6*i%42) := by exact_mod_cast he
  have ha := abs_le.mp (h.estimate 18)
  have hb := abs_le.mp (h.estimate (6*i))
  have h₀ := Hpos
  change -(1:ℝ) ≤ (ρ^18).re*H-C 18 ∧ _ at ha
  have he : (ρ^18).re < (ρ^(6*i)).re := by
    apply lt_of_mul_lt_mul_right _ h₀.le
    linarith only [hc,ha.2,hb.1]
  exact ⟨he.le,fun hu => (he.not_ge hu).elim⟩

theorem far_dist {i : ℕ} (hi : i<7) :
    normSq (ρ^(6*i)-1) ≤ normSq (diagonal ρ) ∧
    (normSq (diagonal ρ) ≤ normSq (ρ^(6*i)-1) → (ρ^(6*i)-1)^14 = diagonal ρ ^14) := by
  have hu (j : ℕ) : normSq (ρ^j-1)=2-2*(ρ^j).re := by
    rw [normSq_sub,←Complex.sq_norm,h.un];simp;ring
  unfold diagonal
  rw [hu,hu]
  obtain ⟨hl,he⟩ := far_re h hi
  refine ⟨by linarith,fun hb => ?_⟩
  rcases he (by linarith) with rfl|rfl
  · rfl
  have ht : ρ^(6*4)-1= -(ρ^(6*4))*(ρ^18-1) := by
    rw [neg_mul,mul_sub,← pow_add,show 6*4+18=42 by decide,h.prim.pow_eq_one];ring
  rw [ht,mul_pow,Even.neg_pow (by decide : Even 14),show 14=7*2 by decide,pow_mul,h.corner]
  simp

end Hepta.Q42

