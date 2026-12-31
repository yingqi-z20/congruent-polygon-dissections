module

public import Poly.SignedRouteDDisk
public import Poly.SignedRouteCDense

@[expose] public section

/-! First reverse edge from the outer annulus in §1 of
`families/环面流.md`. Choosing a direction in any prescribed target
residue class loses only a fixed small part of the radial margin. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex

theorem first_back {p q : ℕ} [NeZero q] {t : ℝ}
    (ht : 1 < t) (ht1 : t-1 < 1) (ht2 : radiusRatio p q-t < 1) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n → ∀ (G : Graph n p q), G.s = (t:ℂ) →
      ∀ y ∈ annulus n p q, ∀ c : Fin q,
        ∃ i : Fin n, residue i = c ∧ y-G.step i ∈ frame n 1 := by
  let d := max (t-1) (radiusRatio p q-t)
  let ε := (1-d)/3
  have hd : d < 1 := max_lt ht1 ht2
  have he : 0 < ε := by unfold ε; linarith
  have ht' : 0 < t := zero_lt_one.trans ht
  obtain ⟨N,hN⟩ := disks (p := p) (q := q) he
  obtain ⟨M,hM⟩ := dense_steps (k := q) ht' he
  refine ⟨max N M,?_⟩
  intro n hn G hs y hy c
  have hu := (hN (le_of_max_le_left hn)).1
  have h₁ : 1-ε < ‖y‖ := lt_of_not_ge (fun h => hy.2 (hu y h))
  have h₂ : ‖y‖ ≤ radiusRatio p q := G.area_bound (.inr c) hy
  let z := (t:ℂ)*cis y.arg
  have hz : ‖z‖ = t := by
    unfold z
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht',cis_norm,mul_one]
  have hdist : ‖y-z‖ = |‖y‖-t| := by
    have e : y-z = ((‖y‖-t : ℝ) : ℂ)*cis y.arg := by
      rw [ofReal_sub,sub_mul,show (‖y‖:ℂ)*cis y.arg = y from norm_mul_exp_arg_mul_I y]
    rw [e,norm_mul,norm_real,Real.norm_eq_abs,cis_norm,mul_one]
  obtain ⟨i,hi,h⟩ := hM (le_of_max_le_right hn) G hs G.hq c z hz
  refine ⟨i,hi,hu _ ?_⟩
  have ha : |‖y‖-t| ≤ d+ε := by
    rw [abs_le]
    constructor
    · linarith [show t-1 ≤ d from le_max_left _ _]
    · linarith [show radiusRatio p q-t ≤ d from le_max_right _ _]
  have hb : ‖y-G.step i‖ ≤ ‖y-z‖ + ‖G.step i-z‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (y-z) (G.step i-z)
  rw [hdist] at hb
  unfold ε at *
  linarith

end Poly.Signed.Flow.Graph
