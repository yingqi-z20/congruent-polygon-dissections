/- The Vandermonde reindexing follows Hepta/Moments.lean, adapted
   from dtq1997/polygon-dissection, RegThree/Moments.lean,
   cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Hepta.Equation

@[expose] public section

/-! Power characters of the circle suffice to detect any nonzero
finitely supported function, even on an infinite angle group. -/

noncomputable section
namespace Poly.DirectSix.Fourier
open Function Finset

theorem vandermonde (s : Finset Circle) (x a : Circle → ℂ) (hx : Injective x)
    (h : ∀ j : ℕ, j < s.card → ∑ z ∈ s, a z * x z ^ j = 0) :
    ∀ z ∈ s, a z = 0 := by
  let e := (Fintype.equivFin s).symm
  let f := fun i => x (e i).val
  have hf : Injective f := hx.comp (Subtype.val_injective.comp e.injective)
  have he : (fun i => a (e i).val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro j
    refine (e.sum_comp (fun z : s => a z.val * x z.val ^ j.val)).trans ?_
    rw [sum_coe_sort s (fun z => a z * x z ^ j.val)]
    exact h j.val (by simpa using j.isLt)
  intro z hz
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
  simpa only [hi,Pi.zero_apply] using congrFun he i

def freq (f : Circle → ℂ) (j : ℕ) := ∑ᶠ y, f y * ((y⁻¹ : Circle):ℂ)^j

variable {f : Circle → ℂ} {m j : ℕ} {u : Fin m → Circle}

theorem freq_as_sum (hs : HasFiniteSupport f) (j : ℕ) :
    freq f j = ∑ z ∈ hs.toFinset, f z * ((z⁻¹ : Circle):ℂ)^j := by
  apply finsum_eq_sum_of_support_subset
  intro z hz
  exact hs.mem_toFinset.mpr (show f z ≠ 0 from fun h => hz (by simp [h]))

theorem freq_live (hs : HasFiniteSupport f) (hne : f ≠ 0) : ∃ j, freq f j ≠ 0 := by
  by_contra! h
  have van := vandermonde hs.toFinset (fun y => ((y⁻¹ : Circle):ℂ)) f
    (Circle.coe_injective.comp inv_injective)
    (fun j _ => (freq_as_sum hs j).symm.trans (h j))
  exact hne (funext fun z => by
    by_contra hz
    exact hz (van z (hs.mem_toFinset.mpr hz)))

theorem freq_odd (hj : freq f j ≠ 0) (ho : ∀ y, f (-y) = -f y) : Odd j := by
  rw [← Nat.not_even_iff_odd]
  intro he
  apply hj
  apply self_eq_neg.mp
  unfold freq
  conv_lhs => rw [← finsum_comp_equiv (Equiv.neg Circle)]
  simp only [Equiv.neg_apply,ho,inv_neg,Circle.coe_neg,he.neg_pow,neg_mul,
    finsum_neg_distrib]

theorem freq_shift (f : Circle → ℂ) (j : ℕ) (v : Circle) :
    freq (fun y => f (y*v)) j = freq f j * (v:ℂ)^j := by
  unfold freq
  rw [← finsum_comp_equiv (Equiv.mulRight v⁻¹), finsum_mul]
  refine finsum_congr fun y => ?_
  simp only [Equiv.coe_mulRight,inv_mul_cancel_right,mul_inv_rev,inv_inv,Circle.coe_mul,
    mul_pow]
  ring

theorem freq_vanish (hs : HasFiniteSupport f) (hker : ∀ y, ∑ i, f (y*u i) = 0)
    (hj : freq f j ≠ 0) : ∑ i, (u i : ℂ)^j = 0 := by
  apply mul_left_cancel₀ hj
  rw [mul_sum,mul_zero]
  simp_rw [← freq_shift, freq]
  have hf (i) (_ : i ∈ univ) : HasFiniteSupport
      (fun y => f (y*u i) * ((y⁻¹ : Circle):ℂ)^j) :=
    (HasFiniteSupport.comp_of_injective (g := Equiv.mulRight (u i)) (f := f)
      (Equiv.mulRight _).injective hs).fun_mul_left _
  rw [sum_finsum_comm univ _ hf]
  simp only [← sum_mul, hker, zero_mul, finsum_zero]

end Poly.DirectSix.Fourier
