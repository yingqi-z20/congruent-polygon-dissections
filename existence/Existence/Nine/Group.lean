module

public import Existence.Nine.Ring
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The dihedral group of order 18 acting on the plane

`r k` rotates by `U^k`, `sr k` maps `z ↦ U^{-k} conj z`.  Labels are the
group elements themselves (left multiplication); the three source layers
are `ZMod 3` and the single target layer is `Unit`. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open DihedralGroup Complex

abbrev H := DihedralGroup 9

theorem U_pow_mod (n : ℕ) : U ^ (n % 9) = U ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 9, pow_add, pow_mul, U_pow_nine, one_pow, mul_one]

theorem U_pow_val_add (a b : ZMod 9) : U ^ (a + b).val = U ^ a.val * U ^ b.val := by
  rw [ZMod.val_add, U_pow_mod, pow_add]

theorem U_pow_val_neg_mul (a : ZMod 9) : U ^ (-a).val * U ^ a.val = 1 := by
  rw [← U_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero]

theorem U_pow_val_sub (a b : ZMod 9) : U ^ (a - b).val = U ^ a.val * U ^ (-b).val := by
  rw [sub_eq_add_neg, U_pow_val_add]

theorem conj_U_pow (k : ℕ) : (starRingEnd ℂ) (U ^ k) * U ^ k = 1 := by
  rw [map_pow, ← mul_pow, mul_comm, U_mul_conj, one_pow]

theorem conj_U_pow_val (a : ZMod 9) : (starRingEnd ℂ) (U ^ a.val) = U ^ (-a).val := by
  have h1 := conj_U_pow a.val
  have h2 := U_pow_val_neg_mul a
  have hu : U ^ a.val ≠ 0 := pow_ne_zero _ U_ne_zero
  exact mul_right_cancel₀ hu (h1.trans h2.symm)

/-- The concrete action on points. -/
def gf : H → ℂ → ℂ
  | r k, z => U ^ k.val * z
  | sr k, z => U ^ (-k).val * (starRingEnd ℂ) z

/-- Orientation sign. -/
def sgn : H → ℤ
  | r _ => 1
  | sr _ => -1

/-- Rotation by `U^k` as a linear isometry. -/
def rotL (k : ℕ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := LinearEquiv.ofBijective (LinearMap.mulLeft ℝ (U ^ k))
    (Equiv.mulLeft₀ (U ^ k) (pow_ne_zero k U_ne_zero)).bijective
  norm_map' z := by
    change ‖U ^ k * z‖ = _
    rw [norm_mul, norm_pow, norm_U, one_pow, one_mul]

@[simp] theorem rotL_apply (k : ℕ) (z : ℂ) : rotL k z = U ^ k * z := rfl

/-- The linear isometry of a group element. -/
def gL : H → (ℂ ≃ₗᵢ[ℝ] ℂ)
  | r k => rotL k.val
  | sr k => conjLIE.trans (rotL (-k).val)

theorem gL_apply (h : H) (z : ℂ) : gL h z = gf h z := by
  cases h <;> rfl

theorem conj_mul_U (k : ZMod 9) (w : ℂ) :
    (starRingEnd ℂ) (U ^ k.val * w) = U ^ (-k).val * (starRingEnd ℂ) w := by
  rw [map_mul, conj_U_pow_val]

theorem gf_mul (a b : H) (z : ℂ) : gf (a * b) z = gf a (gf b z) := by
  cases a with
  | r i =>
    cases b with
    | r j => simp only [r_mul_r, gf]; rw [U_pow_val_add]; ring
    | sr j => simp only [r_mul_sr, gf]; rw [neg_sub, sub_eq_add_neg, U_pow_val_add]; ring
  | sr i =>
    cases b with
    | r j => simp only [sr_mul_r, gf]; rw [conj_mul_U, neg_add, U_pow_val_add]; ring
    | sr j =>
      simp only [sr_mul_sr, gf]
      rw [conj_mul_U, Complex.conj_conj, neg_neg, U_pow_val_sub]; ring

theorem gf_one (z : ℂ) : gf 1 z = z := by
  rw [one_def]; simp [gf]

/-- The homomorphism into the orthogonal group. -/
def g : H →* (ℂ ≃ₗᵢ[ℝ] ℂ) where
  toFun := gL
  map_one' := LinearIsometryEquiv.ext fun z => by rw [gL_apply, gf_one]; rfl
  map_mul' a b := LinearIsometryEquiv.ext fun z => by
    rw [gL_apply, gf_mul]
    change gf a (gf b z) = gL a (gL b z)
    rw [gL_apply, gL_apply]

theorem g_apply (h : H) (z : ℂ) : g h z = gf h z := gL_apply h z

theorem gf_add (h : H) (z w : ℂ) : gf h (z + w) = gf h z + gf h w := by
  cases h <;> simp [gf, mul_add]

theorem gf_neg (h : H) (z : ℂ) : gf h (-z) = -gf h z := by
  cases h <;> simp [gf]

theorem gf_sub (h : H) (z w : ℂ) : gf h (z - w) = gf h z - gf h w := by
  cases h <;> simp [gf, mul_sub]

theorem gf_real_mul (h : H) (t : ℝ) (z : ℂ) : gf h ((t : ℂ) * z) = (t : ℂ) * gf h z := by
  cases h <;> simp [gf] <;> ring

theorem gf_inv (h : H) (z : ℂ) : gf h⁻¹ (gf h z) = z := by
  rw [← gf_mul, inv_mul_cancel, gf_one]

theorem gf_inv' (h : H) (z : ℂ) : gf h (gf h⁻¹ z) = z := by
  rw [← gf_mul, mul_inv_cancel, gf_one]

theorem g_injective : Function.Injective g := by
  intro a b hab
  have h1 : gf a 1 = gf b 1 := by rw [← g_apply, ← g_apply, hab]
  have hI : gf a I = gf b I := by rw [← g_apply, ← g_apply, hab]
  have hp := U_prim
  cases a with
  | r i =>
    cases b with
    | r j =>
      simp only [gf, mul_one] at h1
      have := hp.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h1
      rw [ZMod.val_injective 9 this]
    | sr j =>
      simp only [gf, mul_one, map_one, conj_I] at h1 hI
      rw [h1] at hI
      have : U ^ (-j).val * I = 0 := by linear_combination hI / 2
      simp [U_ne_zero, I_ne_zero] at this
  | sr i =>
    cases b with
    | r j =>
      simp only [gf, mul_one, map_one, conj_I] at h1 hI
      rw [h1] at hI
      have : U ^ j.val * I = 0 := by linear_combination -hI / 2
      simp [U_ne_zero, I_ne_zero] at this
    | sr j =>
      simp only [gf, mul_one, map_one] at h1
      have := hp.pow_inj (ZMod.val_lt (-i)) (ZMod.val_lt (-j)) h1
      have h2 := ZMod.val_injective 9 this
      rw [neg_inj.mp h2]

/-- Decomposition of a sum over the group. -/
def split : (ZMod 9 ⊕ ZMod 9) ≃ H where
  toFun := Sum.elim r sr
  invFun h := match h with
    | r k => Sum.inl k
    | sr k => Sum.inr k
  left_inv x := by cases x <;> rfl
  right_inv h := by cases h <;> rfl

theorem sum_H {M : Type*} [AddCommMonoid M] (f : H → M) :
    ∑ h, f h = (∑ k : ZMod 9, f (r k)) + ∑ k : ZMod 9, f (sr k) := by
  rw [← Fintype.sum_equiv split (fun x => f (split x)) f (fun _ => rfl),
    Fintype.sum_sum_type]
  rfl

/-! ## Layers and labels -/

/-- `9 ↦ 3` reduction. -/
def red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)

/-- The action on the three source layers. -/
def layerAct : H → ZMod 3 → ZMod 3
  | r k, s => s + red k
  | sr k, s => -s - red k

instance : MulAction H (ZMod 3) where
  smul := layerAct
  one_smul s := by
    change layerAct (r 0) s = s
    simp [layerAct]
  mul_smul a b s := by
    change layerAct (a * b) s = layerAct a (layerAct b s)
    cases a <;> cases b <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, layerAct,
      map_add, map_sub] <;> ring

theorem smul_layer (h : H) (s : ZMod 3) : h • s = layerAct h s := rfl

/-- Label index in the manuscript's weight table: `r k ↦ k`, `sr k ↦ 9 + (-k)`. -/
def idx : H → ℕ
  | r k => k.val
  | sr k => 9 + (-k).val

theorem idx_lt (h : H) : idx h < 18 := by
  cases h with
  | r k => simp only [idx]; have := ZMod.val_lt k; omega
  | sr k => simp only [idx]; have := ZMod.val_lt (-k); omega

theorem idx_injective : Function.Injective idx := by
  intro a b hab
  cases a with
  | r i =>
    cases b with
    | r j => simp only [idx] at hab; rw [ZMod.val_injective 9 hab]
    | sr j => simp only [idx] at hab; have := ZMod.val_lt i; omega
  | sr i =>
    cases b with
    | r j => simp only [idx] at hab; have := ZMod.val_lt j; omega
    | sr j =>
      simp only [idx] at hab
      have := ZMod.val_injective 9 (show (-i).val = (-j).val by omega)
      rw [neg_inj.mp this]

/-- Every index below 18 is hit. -/
theorem idx_surj (l : ℕ) (hl : l < 18) : ∃ h, idx h = l := by
  by_cases h9 : l < 9
  · refine ⟨r (l : ZMod 9), ?_⟩
    simp only [idx, ZMod.val_natCast]; omega
  · refine ⟨sr (-((l - 9 : ℕ) : ZMod 9)), ?_⟩
    simp only [idx, neg_neg, ZMod.val_natCast]; omega

theorem red_apply (k : ZMod 9) : red k = ((k.val : ℕ) : ZMod 3) := by
  rw [red, ZMod.castHom_apply, ZMod.cast_eq_val]

/-- The layer of a label, read off its index. -/
theorem src_idx (h : H) : h • (0 : ZMod 3) = ((idx h : ℕ) : ZMod 3) := by
  rw [smul_layer]
  cases h with
  | r k => simp only [layerAct, zero_add, idx, red_apply]
  | sr k =>
    simp only [layerAct, idx, neg_zero, zero_sub]
    rw [← map_neg, red_apply, Nat.cast_add]
    have : ((9 : ℕ) : ZMod 3) = 0 := by decide
    rw [this, zero_add]

end Existence.Nine
