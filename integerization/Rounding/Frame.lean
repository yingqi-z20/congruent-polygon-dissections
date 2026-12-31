module

public import Rounding.FrameMotion

@[expose] public section

/-! Invariant finite colours on labelled point orbits. The collision
criterion is stronger than injectivity on a chosen system of orbit
representatives: it detects a simultaneous transporter for point and layer. -/

noncomputable section
namespace Rounding.Frame
open scoped Classical
open Set
variable {H T : Type} [Group H] [Fintype H] [Fintype T] [MulAction H T]
    (g : H →* (ℂ ≃ₗᵢ[ℝ] ℂ)) {D U : Set ℂ}

/-- Within the prescribed finite list of displacements, any two
equally coloured labelled points belong to one orbit. -/
theorem orbit_colouring (hb : Bornology.IsBounded U)
    (free : ∀ x ∈ D, ∀ h : H, g h x = x → h = 1) (Δ : Finset ℂ) :
    ∃ (C : ℕ) (col : T → ℂ → Fin C), 0 < C ∧ (∀ a, Piecewise univ (col a)) ∧
      (∀ a x, x ∈ D → ∀ h : H, col (h • a) (g h x) = col a x) ∧
      ∀ a b x, x ∈ U → ∀ y, y ∈ U → y - x ∈ Δ → col a x = col b y →
        ∃ h : H, g h x = y ∧ h • a = b := by
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  let V := {z : ℂ | ‖z‖ ≤ M}
  have hV : Bornology.IsBounded V := isBounded_iff_forall_norm_le.mpr ⟨M, fun _ hz => hz⟩
  have hmem (u : H) (x : ℂ) (hx : x ∈ U) : g u x ∈ V :=
    ((g u).norm_map x).trans_le (hM x hx)
  have hp (j : H × H × Δ) : Motion.TranslationPower (transport g Δ j) :=
    shifted_power g _ _
  obtain ⟨n, C, F, c, hC, hc, hsep⟩ := Motion.layers (T := T) (transport g Δ) hp hV
  have pc (a : T) : Piecewise univ (c a) := by
    refine ⟨Finset.univ.image F, ?_⟩
    intro x _ y _ ht
    exact (hc ..).mpr ⟨rfl, fun i => ht _ (Finset.mem_image_of_mem F (Finset.mem_univ i))⟩
  refine ⟨C, normalized g c, hC, piecewise_normalized g pc, normalized_eq g free c, ?_⟩
  intro a b x hx y hy hd he
  let u := norm g x
  let v := norm g y
  have ht := hsep (u, v, ⟨y-x,hd⟩) (u • a) (v • b) (g u x) (hmem u x hx)
  rw [transport_apply g u v hd] at ht
  obtain ⟨hl, hz⟩ := ht (hmem v y hy) he
  exact ⟨v⁻¹ * u, by rw [act_mul, hz, ← act_mul, inv_mul_cancel, act_one],
    by rw [mul_smul, hl, inv_smul_smul]⟩

/-- If no nonidentity group element identifies the two points, equal
colours within the displacement list force equality of both data. -/
theorem colouring (hb : Bornology.IsBounded U)
    (free : ∀ x ∈ D, ∀ h : H, g h x = x → h = 1) (Δ : Finset ℂ) :
    ∃ (C : ℕ) (col : T → ℂ → Fin C), 0 < C ∧ (∀ a, Piecewise univ (col a)) ∧
      (∀ a x, x ∈ D → ∀ h : H, col (h • a) (g h x) = col a x) ∧
      ∀ a b x, x ∈ D ∩ U → ∀ y, y ∈ D ∩ U → y - x ∈ Δ →
        (∀ h : H, g h x = y → h = 1) → col a x = col b y → a = b ∧ x = y := by
  obtain ⟨C, col, hC, pc, heq, hsep⟩ := orbit_colouring (T := T) g hb free Δ
  refine ⟨C, col, hC, pc, heq, ?_⟩
  intro a b x hx y hy hd hfree he
  obtain ⟨k, hk, ha⟩ := hsep a b x hx.2 y hy.2 hd he
  obtain rfl := hfree k hk
  rw [one_smul] at ha
  rw [act_one] at hk
  exact ⟨ha, hk⟩

end Rounding.Frame
