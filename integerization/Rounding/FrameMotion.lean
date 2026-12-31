module

public import Rounding.FrameNorm
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! A displacement in the original coordinates becomes one of finitely
many affine maps after normalizing both endpoints. The linear part is a
finite group element, so a positive power is a translation. -/

noncomputable section
namespace Rounding.Frame
open scoped Classical
open Set

variable {H T : Type} [Group H] (g : H →* (ℂ ≃ₗᵢ[ℝ] ℂ))

def shifted (a : H) (v : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  (g a).toLinearMap.toAffineMap + AffineMap.const ℝ ℂ v

theorem shifted_apply (a : H) (v z : ℂ) : shifted g a v z = g a z + v := rfl

theorem shifted_power [Fintype H] (a : H) (v : ℂ) : Motion.TranslationPower (shifted g a v) := by
  have h (m : ℕ) : ∃ w : ℂ, ∀ x, (shifted g a v : ℂ → ℂ)^[m] x = g (a^m) x + w := by
    induction m with
    | zero =>
      refine ⟨0, fun x => ?_⟩
      rw [Function.iterate_zero_apply, pow_zero, act_one, add_zero]
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨g a w + v, fun x => ?_⟩
      rw [Function.iterate_succ_apply', hw, shifted_apply, map_add, add_assoc,
        pow_succ', act_mul]
  obtain ⟨w, hw⟩ := h (orderOf a)
  refine ⟨_, orderOf_pos a, w, fun x => ?_⟩
  rw [hw, pow_orderOf_eq_one, act_one]

def transport (Δ : Finset ℂ) (j : H × H × Δ) : ℂ →ᵃ[ℝ] ℂ :=
  shifted g (j.2.1 * j.1⁻¹) (g j.2.1 j.2.2.val)

theorem transport_apply {x y : ℂ} {Δ : Finset ℂ} (a b : H) (hd : y - x ∈ Δ) :
    transport g Δ (a,b,⟨y-x,hd⟩) (g a x) = g b y := by
  change g (b * a⁻¹) (g a x) + g b (y - x) = g b y
  rw [← act_mul, inv_mul_cancel_right, ← map_add, add_sub_cancel]

/-- A finite case distinction followed by an affine comparison rule on
each branch is itself a finite affine comparison rule. -/
theorem piecewise_select {A W : Type} [Fintype A] {f : ℂ → A} (hf : Piecewise univ f)
    (b : A → ℂ → W) (hb : ∀ i, Piecewise univ (b i)) :
    Piecewise univ (fun x => b (f x) x) := by
  obtain ⟨t, ht⟩ := hf
  choose s hs using hb
  refine ⟨t ∪ Finset.univ.biUnion s, ?_⟩
  intro x hx y hy he
  have heq := ht x hx y hy (fun l hl => he l (Finset.mem_union_left _ hl))
  change b (f x) x = b (f y) y
  rw [heq]
  exact hs (f y) x hx y hy fun l hl => he l (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hl⟩))

variable [Fintype H] [MulAction H T] {W : Type} {D : Set ℂ}

def normalized (col : T → ℂ → W) (a : T) (x : ℂ) : W :=
  col (norm g x • a) (g (norm g x) x)

theorem piecewise_normalized {col : T → ℂ → W} (hc : ∀ a, Piecewise univ (col a)) (a : T) :
    Piecewise univ (normalized g col a) := by
  apply piecewise_select (piecewise_norm g) (fun h x => col (h • a) (g h x))
  intro h
  exact (hc (h • a)).comp_affine (g h).toLinearMap.toAffineMap (fun _ _ => mem_univ _)

theorem normalized_eq (free : ∀ x ∈ D, ∀ h : H, g h x = x → h = 1)
    (col : T → ℂ → W) (a : T) (x : ℂ) (hx : x ∈ D) (h : H) :
    normalized g col (h • a) (g h x) = normalized g col a x := by
  rw [normalized, normalized, ← mul_smul, ← act_mul, norm_mul g free x hx h]

end Rounding.Frame
