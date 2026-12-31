module

public import Poly.DirectSixFourier

@[expose] public section

/-! A zero sum of at most four unit vectors remains zero under
raising all entries to a power prime to six. -/

noncomputable section
namespace Poly.DirectSix
open Finset Complex
open scoped ComplexConjugate

variable {n : ℕ} {x y z w : ℂ}

private theorem unit_inv (h : ‖x‖ = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

private theorem three_power (h3 : ¬3∣n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hs : x + y + z = 0) : x^n + y^n + z^n = 0 := by
  have hc := congrArg (conj : ℂ → ℂ) hs
  simp only [map_add,map_zero] at hc
  have he : x*y+y*z+z*x = 0 := by
    linear_combination x*y*z * hc - y*z * unit_inv hx - x*z * unit_inv hy -
      x*y * unit_inv hz
  have hxy : y^3 = x^3 := by
    linear_combination (y-x)*(y+x)*hs - (y-x)*he
  have hxz : z^3 = x^3 := by
    linear_combination (z-x)*(z+x)*hs - (z-x)*he
  have h (a : ℂ) : a^n = (a^3)^(n/3) * a^(n%3) := by
    rw [← pow_mul,← pow_add, Nat.div_add_mod]
  rw [h x,h y,h z,hxy,hxz,← mul_add,← mul_add]
  rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h'|h'
  · simp only [h',pow_one,hs,mul_zero]
  · have ht : x^2 + y^2 + z^2 = 0 := by linear_combination (x+y+z)*hs - 2*he
    rw [h',ht,mul_zero]

private theorem pair_power (ho : Odd n) (hs : x+y=0) : x^n+y^n=0 := by
  rw [eq_neg_of_add_eq_zero_left hs,ho.neg_pow,neg_add_cancel]

private theorem four_power (ho : Odd n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hs : x+y+z+w = 0) :
    x^n+y^n+z^n+w^n = 0 := by
  have hc := congrArg (conj : ℂ → ℂ) hs
  simp only [map_add,map_zero] at hc
  have he : (x+y)*(x+z)*(y+z) = 0 := by
    linear_combination (x*y+y*z+z*x)*hs - x*y*z*w*hc + y*z*w*unit_inv hx +
      x*z*w*unit_inv hy + x*y*w*unit_inv hz + x*y*z*unit_inv hw
  rcases mul_eq_zero.mp he with hxy|hyz
  · rcases mul_eq_zero.mp hxy with hxy|hxz
    · have hzw : z+w=0 := by linear_combination hs - hxy
      linear_combination pair_power ho hxy + pair_power ho hzw
    · have hyw : y+w=0 := by linear_combination hs - hxz
      linear_combination pair_power ho hxz + pair_power ho hyw
  · have hxw : x+w=0 := by linear_combination hs - hyz
    linear_combination pair_power ho hyz + pair_power ho hxw

theorem short_power {I : Type*} (ho : Odd n) (h3 : ¬3∣n) (u : I → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (s : Finset I) (hc : s.card ≤ 4) (hs : ∑ i ∈ s, u i = 0) :
    ∑ i ∈ s, u i ^ n = 0 := by
  classical
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 by omega)
    with h|h|h|h|h
  · simp [card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton] at hs
    simpa [hs] using hu i
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
    simp [hij] at hs ⊢
    exact pair_power ho hs
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp h
    simp [hij,hik,hjk,← add_assoc] at hs ⊢
    exact three_power h3 (hu i) (hu j) (hu k) hs
  · obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp h
    simp [hij,hik,hil,hjk,hjl,hkl,← add_assoc] at hs ⊢
    exact four_power ho (hu i) (hu j) (hu k) (hu l) hs

/-- A six-term zero sum whose n-th power sum is nonzero cannot split. -/
theorem indecomposable (ho : Odd n) (h3 : ¬3∣n) (u : Fin 6 → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (hs : ∑ i, u i = 0) (hp : ∑ i, u i ^ n ≠ 0)
    (s : Finset (Fin 6)) (he : ∑ i ∈ s, u i = 0) (hne : s.Nonempty) : s = univ := by
  classical
  by_contra h
  have h' : (sᶜ).Nonempty := ne_empty_iff_nonempty.mp (mt (compl_eq_empty_iff s).mp h)
  have ht : ∑ i ∈ sᶜ, u i = 0 := by
    simpa [he,hs] using sum_add_sum_compl s u
  have two (t : Finset (Fin 6)) (h : t.Nonempty) (ht : ∑ i ∈ t, u i = 0) :
      2 ≤ t.card := by
    have hh := Finset.card_pos.mpr h
    by_contra! h₁
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show t.card=1 by omega)
    rw [sum_singleton] at ht
    simpa [ht] using hu i
  have h₁ := two _ hne he
  have h₂ := two _ h' ht
  have hc := card_add_card_compl s
  rw [Fintype.card_fin] at hc
  apply hp
  rw [← sum_add_sum_compl s,short_power ho h3 u hu _ (by omega) he,
      short_power ho h3 u hu _ (by omega) ht,add_zero]

/-- Grouped vanishing and the mode obstruction force all angles to
have finite order after fixing one placement's angle. -/
theorem finite_directions (ho : Odd n) (h3 : ¬3∣n) (u : Fin 6 → Circle)
    (h0 : u 0 = 1) (O : Prop) (f : Circle → ℂ)
    (hs : Function.HasFiniteSupport f) (hne : f ≠ 0)
    (hker : ∀ y, ∑ i, f (y*u i) = 0) (hodd : O → ∀ y, f (-y) = -f y)
    (hgood : ∀ j : ℕ, (O → Odd j) → ∑ i, (u i:ℂ) ^ (n*j) ≠ 0) :
    (∀ i, IsOfFinOrder (u i:ℂ)) ∧ ∃ j : ℕ, (O → Odd j) ∧ ∑ i, (u i:ℂ) ^ j = 0 := by
  classical
  obtain ⟨j,L,hj,hL,hv⟩ := grouped u O f hs hne hker hodd
  let a (i) := (u i)^L
  let x (i) := (u i:ℂ)^j
  have hs' : ∑ i, x i = 0 := by
    have h (i) (_ : i ∈ univ) : a i ∈ univ.image a := mem_image_of_mem a (mem_univ i)
    rw [← sum_fiberwise_of_maps_to h]
    exact sum_eq_zero fun i _ => hv i
  have hn : ∑ i, x i ^ n ≠ 0 := by
    simpa only [x,← pow_mul,mul_comm j] using hgood j hj
  have ht := indecomposable ho h3 x (by simp [x]) hs' hn _ (hv 1)
    ⟨0,mem_filter.mpr ⟨mem_univ _,by rw [h0,one_pow]⟩⟩
  refine ⟨fun i => isOfFinOrder_iff_pow_eq_one.mpr ⟨L,hL,?_⟩,j,hj,hs'⟩
  have hi : i ∈ univ.filter (fun i => u i ^ L = 1) := by rw [ht]; exact mem_univ i
  rw [← Circle.coe_pow,(mem_filter.mp hi).2,Circle.coe_one]

end Poly.DirectSix
