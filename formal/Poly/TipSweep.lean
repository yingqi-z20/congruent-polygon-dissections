module

public import Poly.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! Summing finitely many jumps while going once around a circle. -/

noncomputable section
namespace Poly.TipSweep
open Set Filter Function Complex Topology
open scoped Real

private def accum (S : Finset Circle) (g : Circle → ℤ) (a : ℝ) :=
  ∑ y ∈ S, if (y : ℂ).arg ≤ a then g y else 0

private theorem accum_right (S : Finset Circle) (g : Circle → ℤ) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, accum S g b = accum S g a := by
  have hs : ∀ᶠ b in 𝓝[>] a, ∀ y ∈ S, ((y : ℂ).arg ≤ b ↔ (y : ℂ).arg ≤ a) := by
    apply (Finset.eventually_all _).mpr
    intro y _
    rcases le_or_gt (y : ℂ).arg a with hy|hy
    · filter_upwards [eventually_mem_nhdsWithin] with b hb
      exact iff_of_true (hy.trans (le_of_lt hb)) hy
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hy)] with b hb
      exact iff_of_false (not_le_of_gt hb) (not_le_of_gt hy)
  filter_upwards [hs] with b hb
  exact Finset.sum_congr rfl fun y hy => if_congr (hb y hy) rfl rfl

private theorem accum_left (S : Finset Circle) (g : Circle → ℤ)
    (hs : support g ⊆ S) (a : ℝ) (ha : a ∈ Ioc (-π) π) :
    ∀ᶠ b in 𝓝[<] a, accum S g b = accum S g a - g (Circle.exp a) := by
  classical
  have h : ∀ᶠ b in 𝓝[<] a, ∀ y ∈ S,
      (if (y : ℂ).arg ≤ b then g y else 0) =
        (if (y : ℂ).arg ≤ a then g y else 0) - (if y = Circle.exp a then g y else 0) := by
    apply (Finset.eventually_all _).mpr
    intro y _
    by_cases hy : y = Circle.exp a
    · subst y
      filter_upwards [eventually_mem_nhdsWithin] with b hb
      rw [Circle.arg_exp ha.1 ha.2]
      simp [not_le_of_gt (show b < a from hb)]
    have hne : (y : ℂ).arg ≠ a := fun he => hy (he ▸ (Circle.exp_arg y).symm)
    rcases hne.lt_or_gt with hl|hl
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hl)] with b hb
      simp [hy,hl.le,hb.le]
    · filter_upwards [eventually_mem_nhdsWithin] with b hb
      simp [hy,not_le_of_gt hl,not_le_of_gt ((show b < a from hb).trans hl)]
  filter_upwards [h] with b hb
  unfold accum
  rw [Finset.sum_congr rfl hb,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hne
    rw [show g (Circle.exp a) = 0 from by_contra fun h' => hne (hs h')]

/-- A right-continuous integer state returns to its starting value after
one turn. Its jumps, localized by left and right probes, sum to zero. -/
theorem total (f g : Circle → ℤ) (hg : HasFiniteSupport g)
    (hr : ∀ a : ℝ, ∀ᶠ b in 𝓝[>] a, f (Circle.exp b) = f (Circle.exp a))
    (hl : ∀ a : ℝ, ∀ᶠ b in 𝓝[<] a, f (Circle.exp b) = f (Circle.exp a) - g (Circle.exp a)) :
    ∑ᶠ y : Circle, g y = 0 := by
  classical
  let S := (show (support g).Finite from hg).toFinset
  have hs : support g ⊆ S := fun _ h => hg.mem_toFinset.mpr h
  let F := fun a : ℝ => f (Circle.exp a) - accum S g a
  have hr' (a) : ∀ᶠ b in 𝓝[>] a, F b = F a := by
    filter_upwards [hr a, accum_right S g a] with b hb hb'
    dsimp only [F]
    rw [hb,hb']
  have hc : ContinuousOn F (Ioc (-π) π) := by
    intro a ha
    have he : ∀ᶠ b in 𝓝 a, F b = F a := by
      have hl' : ∀ᶠ b in 𝓝[<] a, F b = F a := by
        filter_upwards [hl a,accum_left S g hs a ha] with b hb hb'
        dsimp only [F]
        rw [hb,hb']
        abel
      filter_upwards [eventually_nhdsWithin_iff.mp hl',eventually_nhdsWithin_iff.mp (hr' a)]
        with b h₁ h₂
      rcases lt_trichotomy b a with h|h|h
      · exact h₁ h
      · exact congrArg F h
      · exact h₂ h
    exact (ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := F a)) he).continuousWithinAt
  have hπ : -π < π := neg_lt_self Real.pi_pos
  obtain ⟨b,hb,he⟩ := (Filter.Eventually.and
      (show ∀ᶠ b in 𝓝[>] (-π), b ∈ Ioc (-π) π from Ioc_mem_nhdsGT hπ) (hr' (-π))).exists
  have h : F (-π) = F π := he.symm.trans (isPreconnected_Ioc.constant hc hb ⟨hπ,le_rfl⟩)
  have hp : Circle.exp (-π) = Circle.exp π := by
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp,exp_mul_I,exp_mul_I]
    simp
  have hm : accum S g (-π) = 0 :=
    Finset.sum_eq_zero fun y _ => ite_eq_right (not_le_of_gt (neg_pi_lt_arg _))
  have hM : accum S g π = ∑ y ∈ S, g y :=
    Finset.sum_congr rfl fun y _ => ite_eq_left (arg_le_pi _)
  rw [finsum_eq_sum_of_support_subset _ hs]
  dsimp only [F] at h
  rw [hp,hm,hM] at h
  omega

end Poly.TipSweep
