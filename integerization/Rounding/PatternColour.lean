module

public import Rounding.Frame
public import Rounding.LayerAction
public import Rounding.PatternPath
public import Rounding.PatternLabels
public import Mathlib.Algebra.Group.Action.Sum

@[expose] public section

/-! Uniform equivariant colours and ports for translated layers.
Normalization uses the physical point x + pᵤ. A bounded path contributes
one of finitely many offset differences plus the difference of two layer
translations. On collisions the layer translation cancels via δ. -/

noncomputable section
open scoped Classical
open Set
namespace Rounding.Pattern.Symmetry
variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {P : Pattern Γ I S T} {D : Set ℂ} (sym : P.Symmetry H D) {R : ℝ} {d B : ℕ}

def physicalDomain : Set ℂ := {y | ∃ u, ∃ x ∈ D, x + sym.p u = y}

theorem physical_free
    (hphys : ∀ x ∈ D, ∀ u : S ⊕ T, ∀ h : H, sym.g h (x + sym.p u) = x + sym.p u → h = 1)
    (y : ℂ) (hy : y ∈ sym.physicalDomain) (h : H) (he : sym.g h y = y) : h = 1 := by
  obtain ⟨u, x, hx, rfl⟩ := hy
  exact hphys x hx u h he

private theorem piecewise_shift {W : Type} {f : ℂ → W} (hf : Piecewise univ f) (v : ℂ) :
    Piecewise D (fun x => f (x + v)) :=
  hf.comp_affine (AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ v) (fun _ _ => mem_univ _)

variable [Fintype H] [Fintype I]

/-- Normalize the physical source before numbering outgoing edge types.
The same source label and location give the same permutation of types. -/
theorem ports
    (hphys : ∀ x ∈ D, ∀ u : S ⊕ T, ∀ h : H, sym.g h (x + sym.p u) = x + sym.p u → h = 1)
    (hB : Fintype.card I ≤ B) :
    ∃ port : I → ℂ → Fin B, (∀ i, Piecewise D (port i)) ∧
      (∀ h : H, ∀ i x, x ∈ D →
        port (h • i) (sym.move h (.inl (P.src i)) x) = port i x) ∧
      ∀ x i j, P.src i = P.src j → port i x = port j x → i = j := by
  let code : I → Fin B := Fin.castLE hB ∘ Fintype.equivFin I
  let port (i : I) (x : ℂ) := code (Frame.norm sym.g (x + sym.p (.inl (P.src i))) • i)
  have hinj : Function.Injective code :=
    (Fin.castLE_injective hB).comp (Fintype.equivFin I).injective
  refine ⟨port, ?_, ?_, ?_⟩
  · intro i
    exact piecewise_shift ((Frame.piecewise_norm sym.g).map (fun h => code (h • i))) _
  · intro h i x hx
    have hm : x + sym.p (.inl (P.src i)) ∈ sym.physicalDomain :=
      ⟨_, x, hx, rfl⟩
    unfold port
    rw [sym.src, ← actTag_inl, sym.physical, ← mul_smul,
      Frame.norm_mul sym.g (sym.physical_free hphys) _ hm h]
  · intro x i j hs he
    unfold port at he
    rw [hs] at he
    exact (MulAction.toPerm (Frame.norm sym.g _)).injective (hinj he)

variable [Fintype S] [Fintype T]

/-- Uniform proper labels for every component, equivariant on the domain
of general points and decided by finite affine comparisons. -/
theorem colours
    (hfree : ∀ x ∈ D, ∀ h : H, x - sym.g h x ∈ Γ → h = 1)
    (hphys : ∀ x ∈ D, ∀ u : S ⊕ T, ∀ h : H, sym.g h (x + sym.p u) = x + sym.p u → h = 1)
    (hD : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D)
    (hr : ∀ u x, x ∈ P.layer u → ‖x‖ ≤ R)
    (hB : Fintype.card I ≤ B) (L : ℕ) :
    ∃ (C : ℕ) (col : S ⊕ T → ℂ → Fin C) (port : I → ℂ → Fin B),
      (∀ u, Piecewise D (col u)) ∧ (∀ i, Piecewise D (port i)) ∧
      (∀ h : H, ∀ u x, x ∈ D → col (actTag h u) (sym.move h u x) = col u x) ∧
      (∀ h : H, ∀ i x, x ∈ D →
        port (h • i) (sym.move h (.inl (P.src i)) x) = port i x) ∧
      ∀ z ∈ D, ∀ A : Atlas (P.graph z) d B,
        (∀ x y k, A.ρ x y ≤ k ↔ (P.graph z).Link x y k) → A.Proper (P.labels z col port) L := by
  obtain ⟨M, hM⟩ := (Set.finite_range sym.p).isBounded.exists_norm_le
  let U := {x : ℂ | ‖x‖ ≤ R + M}
  have hb : Bornology.IsBounded U := isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hx => hx⟩
  have hU (u : S ⊕ T) (x : ℂ) (hx : x ∈ P.layer u) : x + sym.p u ∈ U :=
    (norm_add_le _ _).trans (add_le_add (hr u x hx) (hM _ (mem_range_self u)))
  let Δ := ((P.steps (Cover.conflict B L)) ×ˢ Finset.univ).image
    (fun t : Γ × (S ⊕ T) × (S ⊕ T) => (t.1 : ℂ) + (sym.p t.2.1 - sym.p t.2.2))
  obtain ⟨C, c, _, hc, hce, hsep⟩ :=
    Frame.orbit_colouring (T := S ⊕ T) sym.g hb (sym.physical_free hphys) Δ
  let col (u : S ⊕ T) (x : ℂ) := c u (x + sym.p u)
  obtain ⟨port, hp, hpe, hpinj⟩ := sym.ports hphys hB
  refine ⟨C, col, port, fun u => piecewise_shift (hc u) _, hp, ?_, hpe, ?_⟩
  · intro h u x hx
    unfold col
    rw [sym.physical]
    have hm : x + sym.p u ∈ sym.physicalDomain := ⟨u, x, hx, rfl⟩
    have ht : actTag h u = h • u := by cases u <;> rfl
    rw [ht]
    exact hce _ _ hm h
  intro z hz A ha
  constructor
  · intro x y hd he
    have hΔ : z + (y.val.2 : ℂ) + sym.p y.val.1 -
        (z + (x.val.2 : ℂ) + sym.p x.val.1) ∈ Δ := by
      refine Finset.mem_image.mpr ⟨(y.val.2-x.val.2, y.val.1, x.val.1),
        Finset.mem_product.mpr ⟨link_steps ((ha x y _).mp hd), Finset.mem_univ _⟩, ?_⟩
      rw [add_sub_add_comm, add_sub_add_left_eq_sub]
      rfl
    obtain ⟨h, hxy, htag⟩ := hsep x.val.1 y.val.1 _ (hU _ _ x.property) _
      (hU _ _ y.property) hΔ he
    have ht : actTag h x.val.1 = y.val.1 :=
      (show actTag h x.val.1 = h • x.val.1 by cases x.val.1 <;> rfl).trans htag
    have hm := sym.physical h x.val.1 (z + (x.val.2 : ℂ))
    rw [ht, hxy] at hm
    have hmove := add_right_cancel hm
    have hone : h = 1 := by
      apply hfree _ (hD z hz x.val.2)
      rw [← sub_add_sub_cancel _ (z + (y.val.2 : ℂ)) _, add_sub_add_left_eq_sub]
      refine Γ.add_mem (Γ.sub_mem x.val.2.property y.val.2.property) ?_
      rw [← hmove, sym.move_apply, add_sub_cancel_left]
      exact (sym.δ h x.val.1).property
    subst h
    rw [actTag_one] at ht
    rw [sym.move_one] at hmove
    exact Subtype.ext (Prod.ext ht (Subtype.ext (add_left_cancel hmove)))
  · intro e e' hs he
    have hz' : e.val.2 = e'.val.2 := congrArg (fun x => x.val.2) hs
    have hsrc : P.src e.val.1 = P.src e'.val.1 :=
      Sum.inl.inj (congrArg (fun x => x.val.1) hs)
    change port e.val.1 (z + (e.val.2 : ℂ)) = port e'.val.1 (z + (e'.val.2 : ℂ)) at he
    rw [hz'] at he
    exact Subtype.ext (Prod.ext (hpinj _ _ _ hsrc he) hz')

end Rounding.Pattern.Symmetry
