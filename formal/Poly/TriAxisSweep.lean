module

public import Poly.Basic

@[expose] public section

/-! An interval estimate for a finite collection of jumps, proved by
summation by parts. This uses no integration or genericity convention. -/
noncomputable section
namespace Poly.TriAxis
open Set Function Filter Topology

private def partialSum (S : Finset ℝ) (g : ℝ → ℤ) (x : ℝ) :=
  ∑ y ∈ S, if y ≤ x then g y else 0

private theorem partial_right (S : Finset ℝ) (g : ℝ → ℤ) (x : ℝ) :
    ∀ᶠ z in 𝓝[>] x, partialSum S g z = partialSum S g x := by
  have hs : ∀ᶠ z in 𝓝[>] x, ∀ y ∈ S, (y ≤ z ↔ y ≤ x) := by
    apply (Finset.eventually_all _).mpr
    intro y _
    rcases le_or_gt y x with hy|hy
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact iff_of_true (hy.trans (le_of_lt hz)) hy
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hy)] with z hz
      exact iff_of_false (not_le_of_gt hz) (not_le_of_gt hy)
  filter_upwards [hs] with z hz
  exact Finset.sum_congr rfl fun y hy => if_congr (hz y hy) rfl rfl

private theorem partial_left (S : Finset ℝ) (g : ℝ → ℤ) (hs : support g ⊆ S) (x : ℝ) :
    ∀ᶠ z in 𝓝[<] x, partialSum S g z = partialSum S g x - g x := by
  have h : ∀ᶠ z in 𝓝[<] x, ∀ y ∈ S,
      (if y ≤ z then g y else 0) =
        (if y ≤ x then g y else 0) - (if y = x then g y else 0) := by
    apply (Finset.eventually_all _).mpr
    intro y _
    rcases lt_trichotomy y x with hy|hy|hy
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hy)] with z hz
      simp [hy.ne,hy.le,hz.le]
    · subst y
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      simp [not_le_of_gt (show z < x from hz)]
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      simp [hy.ne',not_le_of_gt hy,not_le_of_gt ((show z < x from hz).trans hy)]
  filter_upwards [h] with z hz
  unfold partialSum
  rw [Finset.sum_congr rfl hz,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hne
    rw [show g x = 0 from by_contra fun h' => hne (hs h')]

private theorem partial_eq (S : Finset ℝ) (f g : ℝ → ℤ)
    (hs : support g ⊆ S)
    (hr : ∀ x, ∀ᶠ z in 𝓝[>] x, f z = f x)
    (hl : ∀ x, ∀ᶠ z in 𝓝[<] x, f z = f x + g x)
    (a : ℝ) (ha : f a = 0) (hb : ∀ x ∈ S, a < x) (x : ℝ) :
    partialSum S g x = -f x := by
  let F := fun z => f z + partialSum S g z
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    have hh : ∀ᶠ z in 𝓝 y, F z = F y := by
      filter_upwards [eventually_nhdsWithin_iff.mp (hr y),eventually_nhdsWithin_iff.mp (hl y),
        eventually_nhdsWithin_iff.mp (partial_right S g y),
        eventually_nhdsWithin_iff.mp (partial_left S g hs y)] with z hz₁ hz₂ hz₃ hz₄
      rcases lt_trichotomy z y with h|rfl|h
      · dsimp only [F]
        rw [hz₂ h,hz₄ h]
        abel
      · rfl
      · dsimp only [F]
        rw [hz₁ h,hz₃ h]
    exact ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := F y)) hh
  have h : F x = F a := isPreconnected_univ.constant hc.continuousOn (mem_univ _) (mem_univ _)
  have he : partialSum S g a = 0 :=
    Finset.sum_eq_zero fun y hy => ite_eq_right (not_le_of_gt (hb y hy))
  dsimp only [F] at h
  omega

private theorem estimate (S : Finset ℝ) (g : ℝ → ℤ) (a b : ℝ) (hab : a ≤ b)
    (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hp : ∀ x ∈ S, -1 ≤ partialSum S g x) :
    ∑ y ∈ S, (g y : ℝ)*(y-b) ≤ b-a := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => simpa using hab
  | insert x S hmax ih =>
    have hx := hs x (Finset.mem_insert_self ..)
    have hne : x ∉ S := fun h => (hmax x h).false
    have hb : ∀ y ∈ S, a ≤ y ∧ y ≤ x := fun y hy =>
      ⟨(hs y (Finset.mem_insert_of_mem hy)).1,(hmax y hy).le⟩
    have ht : ∀ y ∈ S, -1 ≤ partialSum S g y := by
      intro y hy
      have h := hp y (Finset.mem_insert_of_mem hy)
      simpa [partialSum,hne,not_le_of_gt (hmax y hy)] using h
    have hm : (-1:ℝ) ≤ ∑ y ∈ insert x S, (g y : ℝ) := by
      have h := hp x (Finset.mem_insert_self ..)
      have he : partialSum (insert x S) g x = ∑ y ∈ insert x S, g y := by
        apply Finset.sum_congr rfl
        intro y hy
        apply ite_eq_left
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact le_rfl
        · exact (hmax y hy).le
      rw [he] at h
      exact_mod_cast h
    have he : ∑ y ∈ insert x S, (g y : ℝ)*(y-b) =
        (∑ y ∈ insert x S, (g y : ℝ))*(x-b) + ∑ y ∈ S, (g y : ℝ)*(y-x) := by
      have heq : ∑ y ∈ insert x S, (g y : ℝ)*(y-x) = ∑ y ∈ S, (g y : ℝ)*(y-x) := by
        rw [Finset.sum_insert hne,sub_self,mul_zero,zero_add]
      rw [Finset.sum_mul,← heq,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [he]
    linarith [ih x hx.1 hb ht,mul_le_mul_of_nonpos_right hm (sub_nonpos.mpr hx.2)]

/-- The length represented by a sequence of left-minus-right jumps is
bounded by the length of the containing interval. -/
theorem sweep_bound (S : Finset ℝ) (f g : ℝ → ℤ) {a b : ℝ} (hab : a ≤ b)
    (hs : support g ⊆ S) (hb : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (hu : ∀ x, f x ≤ 1) (h₁ : f (a-1) = 0) (h₂ : f b = 0)
    (hr : ∀ x, ∀ᶠ z in 𝓝[>] x, f z = f x)
    (hl : ∀ x, ∀ᶠ z in 𝓝[<] x, f z = f x + g x) :
    ∑ y ∈ S, (g y : ℝ)*(y/2) ≤ (b-a)/2 := by
  have hh := partial_eq S f g hs hr hl (a-1) h₁
    (fun x hx => by linarith [(hb x hx).1])
  have hp : ∀ x ∈ S, -1 ≤ partialSum S g x := fun x _ => by
    rw [hh]
    exact neg_le_neg (hu x)
  have he : partialSum S g b = ∑ y ∈ S, g y := by
    exact Finset.sum_congr rfl fun y hy => ite_eq_left (hb y hy).2
  rw [hh,h₂,neg_zero] at he
  have hsum : (∑ y ∈ S, (g y : ℝ)) = 0 := by exact_mod_cast he.symm
  have h := estimate S g a b hab hb hp
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,zero_mul,sub_zero] at h
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right h zero_le_two

end Poly.TriAxis
