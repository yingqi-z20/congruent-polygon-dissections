module

public import Rounding.CutoffLayer
public import Rounding.CutoffError

@[expose] public section

/-! Window truncation in lemma E, §2 of `families/整数化.md`. Each short
balanced summand is scaled as a whole, with a minus sign because the
input is f-g. The resulting perturbation retains the same locality
radius and congestion bound. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
open Cutoff
variable {V E : Type} {d : ℕ} (G : Graph V E)

private theorem packed_shrink (π : V → Grid d) {S s : Finset E} {n R : ℕ} {M : ℝ}
    (a : Fin n → E → ℝ) (w : Fin n → ℝ) (hs : s ⊆ S)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hbal : ∀ i, G.Bal S (a i))
    (hloc : ∀ i, ∀ e ∈ S, ∀ e' ∈ S, a i e ≠ 0 → a i e' ≠ 0 →
      π (G.src e') ∈ box (π (G.src e)) R)
    (hbound : ∀ e ∈ S, ∑ i, |a i e| ≤ M)
    (hsub : ∀ i e, e ∈ S → w i ≠ 0 → a i e ≠ 0 → e ∈ s)
    {z : E → ℝ} (hz : ∀ e ∈ s, z e = -(∑ i, w i * a i e)) :
    G.Packed s π R M z := by
  refine ⟨n,fun i e => -(w i * a i e),?_,?_,?_,?_⟩
  · intro i p
    have hb := hbal i p
    rw [← neg_zero,← mul_zero (w i),← hb,Finset.mul_sum,← Finset.sum_neg_distrib]
    simp only [neg_mul,mul_assoc]
    apply Finset.sum_subset hs
    intro e he hen
    by_cases hi : w i = 0
    · simp [hi]
    have he' : a i e = 0 := by_contra fun h => hen (hsub i e he hi h)
    simp [he']
  · intro i e he e' he' h h'
    exact hloc i e (hs he) e' (hs he') (fun h₀ => h (by simp [h₀])) (fun h₀ => h' (by simp [h₀]))
  · intro e he
    rw [hz e he,Finset.sum_neg_distrib]
  · intro e he
    refine le_trans (Finset.sum_le_sum ?_) (hbound e (hs he))
    intro i _
    rw [abs_neg,abs_mul,abs_of_nonneg (hw i).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw i).2

theorem cutoff (π : V → Grid d) (S s a : Finset E) (f g z : E → ℝ)
    {R P H t : ℕ} {M ε : ℝ} (hH : 1 ≤ H) (hM : 0 ≤ M) (_hε : 0 < ε)
    (hscale : M ≤ ε * H)
    (has : a ⊆ s) (hs : s ⊆ S)
    (ha : ∀ e ∈ a, π (G.src e) ∈ box 0 P)
    (hwin : ∀ e ∈ S, π (G.src e) ∈ box 0 (P+(R+1)*(H*t+4)) → e ∈ s)
    (hp : G.Packed S π R M z)
    (hz : ∀ e ∈ s, z e = f e - g e)
    (hg : ∀ e ∈ s, ε ≤ g e ∧ g e ≤ 1-ε) :
    ∃ y : E → ℝ, G.Packed s π R M (y-f) ∧ (∀ e ∈ a, y e = g e) ∧
      (∀ e ∈ s, max (min 0 (f e) - y e) 0 + max (y e - max 1 (f e)) 0 ≤ M/(2:ℝ)^t) ∧
      ∀ e ∉ s, y e = f e := by
  obtain ⟨n,u,hbal,hloc,hz',hu⟩ := hp
  let x (e : E) := π (G.src e)
  choose j hj using fun i => first_layer P R S x (u i) (hloc i)
  let w (i : Fin n) := weight H t (j i)
  let y (e : E) := if e ∈ s then f e - ∑ i, w i * u i e else f e
  have hy (e : E) (he : e ∈ s) : y e = f e - ∑ i, w i * u i e := ite_eq_left he
  refine ⟨y,?_,?_,?_,fun e he => ite_eq_right he⟩
  · refine G.packed_shrink π u w hs (fun i => ⟨weight_nonneg ..,weight_le ..⟩)
      hbal hloc hu ?_ ?_
    · intro i e he hn hne
      exact hwin e he (layer_window hn (hj i e he hne).2)
    · intro e he
      rw [Pi.sub_apply,hy e he,sub_right_comm,sub_self,zero_sub]
  · intro e he
    have hu' (i) : w i * u i e = u i e := by
      by_cases h : u i e = 0
      · rw [h,mul_zero]
      have hi := (hj i e (hs (has he)) h).1
      have he₀ : layer P R (x e) = 0 := layer_core R (ha e he)
      have hi₀ := Nat.eq_zero_of_le_zero (hi.trans he₀.le)
      unfold w
      rw [hi₀,weight_zero,one_mul]
    rw [hy e (has he)]
    simp_rw [hu']
    rw [hz' e (hs (has he)),hz e (has he),sub_sub_cancel]
  · intro e he
    let k := layer P R (x e)
    rw [hy e he]
    apply slack (weight_nonneg H t k) (weight_le H t k) (by positivity) (hg e he)
    exact interpolation hH hscale j k (fun i => u i e)
      (fun i => hj i e (hs he)) ((hz' e (hs he)).trans (hz e he)) (hu e (hs he))

end Rounding.Graph
