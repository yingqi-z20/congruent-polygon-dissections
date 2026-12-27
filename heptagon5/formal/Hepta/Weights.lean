module
public import Hepta.LiftFour
public import Hepta.Pairing

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Function Finset Complex AddMonoidAlgebra
open scoped ComplexConjugate

abbrev Weight := Circle →* R
abbrev scalar : ℂ →+* R := singleZeroRingHom

def wave (d : Rate) (k : ℕ) : Weight where
  toFun y := single (d y) ((y:ℂ)^k)
  map_one' := by simp [← one_def]
  map_mul' x y := by simp [single_mul_single,mul_pow]

theorem wave_at (d : Rate) (k) (y) : At (wave d k y) (d y) := ⟨_,rfl⟩
theorem wave_pulse (d : Rate) (k) (y) : Pulse (wave d k y) := by
  change single (d y) ((y:ℂ)^k) * dagger (single (d y) ((y:ℂ)^k)) = 1
  simp [single_mul_single, ← inv_eq_conj (Circle.norm_coe y), inv_pow,
    pow_ne_zero _ (Circle.coe_ne_zero y),← one_def]

theorem powered_at {x : R} {d : ℚ} (h : At x d) (n : ℕ) : At (x^n) (n*d) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a^n,by rw [single_pow,nsmul_eq_mul]⟩

theorem wave_neg (d : Rate) (k) : wave d k (-1) = (-1 : R)^k := by
  change single (d (-1)) (((-1:Circle):ℂ)^k) = _
  rw [Rate.negOne,Circle.coe_neg,Circle.coe_one]
  change scalar ((-1 : ℂ) ^ k) = _
  rw [map_pow,map_neg,map_one]

@[simp] theorem eval_single (a : ℚ) (z : ℂ) : evalOne (single a z) = z := by
  simp [evalOne,liftNCRingHom_single]

@[simp] theorem eval_scalar (z : ℂ) : evalOne (scalar z) = z := eval_single 0 z

@[simp] theorem eval_wave (d : Rate) (k) (y) : evalOne (wave d k y) = (y:ℂ)^k :=
  eval_single _ _

theorem scalar_ne {z : ℂ} (h : z ≠ 0) : scalar z ≠ 0 :=
  fun e => h (by simpa using congrArg evalOne e)

theorem dagger_of_pulse {τ : Weight} (h : ∀ y, Pulse (τ y)) (y : Circle) :
    dagger (τ y) = τ y⁻¹ := by
  apply mul_left_cancel₀ (h y).ne
  rw [← map_mul,mul_inv_cancel,map_one]
  exact h y

def T (τ : Weight) (f : Circle → ℂ) := ∑ᶠ y, τ y * scalar (f y)

variable {f : Circle → ℂ} {τ : Weight}

theorem T_fin (τ : Weight) (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun y => τ y * scalar (f y)) :=
  (hf.comp (map_zero scalar)).fun_mul_right τ

theorem T_sum {ι : Type*} [Fintype ι] (τ : Weight) {F : ι → Circle → ℂ}
    (h : ∀ i, HasFiniteSupport (F i)) :
    T τ (fun y => ∑ i, F i y) = ∑ i, T τ (F i) := by
  simp only [T,map_sum,mul_sum]
  exact finsum_sum_comm _ _ (fun i _ => T_fin τ (h i))

theorem T_shift (τ : Weight) (u : Circle) (f : Circle → ℂ) :
    T τ (fun y => f (y*u)) = τ u⁻¹ * T τ f := by
  unfold T
  rw [← finsum_comp_equiv (Equiv.mulRight u⁻¹),mul_finsum]
  simp [mul_assoc,mul_left_comm]

@[simp] theorem T_zero (τ : Weight) : T τ 0 = 0 := by simp [T]

theorem T_odd (τ : Weight) (ho : ∀ y, f (-y) = - f y) (h : T τ f ≠ 0) :
    τ (-1) = -1 := by
  have he := T_shift τ (-1) f
  have ht (y) : f (y * -1) = -f y := by rw [mul_neg_one,ho]
  rw [show (fun y => f (y * -1)) = -f from funext ht,inv_neg,inv_one] at he
  have hm : T τ (-f) = -1 * T τ f := by simp [T,finsum_neg_distrib]
  exact mul_right_cancel₀ h (he.symm.trans hm)

theorem T_detect (d : Rate) (hf : HasFiniteSupport f) (hn : f ≠ 0) :
    ∃ k, T (wave d k) f ≠ 0 := by
  classical
  by_contra! hall
  let s := hf.toFinset
  let e := (Fintype.equivFin s).symm
  let y := fun i => (e i).val
  have hi : Injective (fun i => (y i:ℂ)) :=
    Circle.coe_injective.comp (Subtype.val_injective.comp e.injective)
  have hz : (fun i => f (y i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro j
    have he := congrArg evalOne (hall j.val)
    rw [T,map_finsum _ (T_fin _ hf),map_zero] at he
    simp only [map_mul,eval_scalar,eval_wave] at he
    refine (e.sum_comp (fun u : s => f u.val * (u.val:ℂ)^j.val)).trans ?_
    rw [sum_coe_sort s (fun z => f z * (z:ℂ)^j.val)]
    rw [finsum_eq_sum_of_support_subset (s := s) _ (by
      intro z hz
      exact hf.mem_toFinset.mpr (show f z ≠ 0 from fun hh => hz (by simp [hh])))] at he
    simpa only [mul_comm] using he
  apply hn
  funext z
  by_contra h
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hf.mem_toFinset.mpr h⟩
  exact h (by simpa [y,hi] using congrFun hz i)

end Hepta.Gr
