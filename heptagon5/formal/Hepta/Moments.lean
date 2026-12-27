/- Adapted from dtq1997/polygon-dissection, RegThree/Moments.lean
   revision cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0.
   Modified for Hepta. See ../NOTICE and ../LICENSE. -/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section
/-! The power moments of any finite point mass. Removing translations by induction. -/
namespace Hepta
open Function Finset

def moment (k : ℕ) (w : ℂ → ℤ) : ℂ := ∑ᶠ z, (w z : ℂ) * z^k

@[simp] theorem moment_zero (k : ℕ) : moment k 0 = 0 := by simp [moment]

variable {u v w : ℂ → ℤ}

theorem on_support (hw : HasFiniteSupport w) (f : ℂ → ℂ) :
    (∑ᶠ z, (w z : ℂ) * f z) = ∑ z ∈ hw.toFinset, (w z : ℂ) * f z := by
  apply finsum_eq_sum_of_support_subset
  intro z hz
  exact hw.mem_toFinset.mpr (show w z ≠ 0 from fun h => hz (by simp [h]))

theorem moment_eq_zero (hw : HasFiniteSupport w) (h : ∀ k, moment k w = 0) : w = 0 := by
  classical
  let s := hw.toFinset
  let e := (Fintype.equivFin s).symm
  let f := fun i => (e i).val
  have hf : Injective f := Subtype.val_injective.comp e.injective
  have he : (fun i => (w (f i) : ℂ)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro j
    refine (e.sum_comp (fun z : s => (w z.val : ℂ)*z.val^j.val)).trans ?_
    rw [sum_coe_sort s (fun z => (w z : ℂ)*z^j.val)]
    exact (on_support hw (fun z => z^j.val)).symm.trans (h j.val)
  ext z
  by_contra hn
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hw.mem_toFinset.mpr hn⟩
  have ht : (w z : ℂ) = 0 := by simpa [f,hi] using congrFun he i
  exact hn (by exact_mod_cast ht)

theorem moment_add (hu : HasFiniteSupport u) (hv : HasFiniteSupport v) (k : ℕ) :
    moment k (u + v) = moment k u + moment k v := by
  have hf {g : ℂ → ℤ} (hg : HasFiniteSupport g) : HasFiniteSupport (fun z => (g z : ℂ) * z^k) :=
    (hg.comp (g := fun a : ℤ => (a : ℂ)) (by simp)).mul_left (fun z => z^k)
  simp only [moment,Pi.add_apply,Int.cast_add,add_mul,finsum_add_distrib (hf hu) (hf hv)]

theorem moment_shift (hw : HasFiniteSupport w) {k : ℕ} (h : ∀ j < k, moment j w = 0) (t : ℂ) :
    moment k (fun z => w (z-t)) = moment k w := by
  unfold moment
  rw [← finsum_comp_equiv (Equiv.addRight t)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  rw [on_support hw (fun z => (z+t)^k),on_support hw (fun z => z^k)]
  simp only [add_pow,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_range_succ]
  have hz (j) (hj : j ∈ range k) :
      (∑ z ∈ hw.toFinset, (w z : ℂ) * (z^j * t^(k-j) * (k.choose j : ℂ))) = 0 := by
    simp only [← mul_assoc,← Finset.sum_mul]
    rw [← on_support hw (fun z => z^j),show (∑ᶠ z, (w z : ℂ) * z^j) = 0 from h j (mem_range.mp hj)]
    simp
  rw [Finset.sum_eq_zero hz]
  simp

end Hepta
