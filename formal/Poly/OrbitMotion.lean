module

public import Poly.CommonCenter

@[expose] public section

/-! The two regular actions of the dihedral symmetries. -/

noncomputable section
namespace Poly.Common
open Hepta Set Complex
variable {n : ℕ}

theorem sym_frame (hn : 0 < n) (a : Bool × Fin n) :
    sym n a '' frame n 1 = frame n 1 :=
  crown_motion hn _ (sym_zero a) (show (1 : ℂ) ∈ crown n 1 from rfl) (sym_one a)

theorem sym_add (a : Bool × Fin n) (x y : ℂ) :
    sym n a (x+y) = sym n a x + sym n a y := by
  rcases a with ⟨b,j⟩
  cases b <;> simp [sym_apply,mul_add]

theorem sym_neg (a : Bool × Fin n) (x : ℂ) :
    sym n a (-x) = -sym n a x := by
  rcases a with ⟨b,j⟩
  cases b <;> simp [sym_apply]

/-- The established left action, evaluated at the identity index, contains
every motion fixing zero and preserving the polygon. -/
theorem sym_exists (hn : 0 < n) (g : Iso) (h0 : g 0 = 0)
    (hg : g '' frame n 1 = frame n 1) : ∃ a, sym n a = g := by
  obtain ⟨e,he⟩ := sym_perm hn g h0 hg
  let o : Bool × Fin n := (false,⟨0,hn⟩)
  refine ⟨e o,IsometryEquiv.ext fun z => ?_⟩
  rw [he]
  simp [sym_apply,o]

/-- Precomposing all the symmetries by a fixed symmetry reorders their list. -/
theorem sym_right_perm (hn : 0 < n) (g : Iso) (h0 : g 0 = 0)
    (hg : g '' frame n 1 = frame n 1) :
    ∃ e : (Bool × Fin n) ≃ (Bool × Fin n), ∀ a, sym n (e a) = g.trans (sym n a) := by
  have aux (a : Bool × Fin n) : ∃ c, sym n c = g.trans (sym n a) := by
    apply sym_exists hn
    · rw [IsometryEquiv.trans_apply, h0, sym_zero]
    · change (fun z => sym n a (g z)) '' frame n 1 = _
      rw [← image_image, hg, sym_frame hn]
  choose f hf using aux
  have hi : Function.Injective f := by
    intro a b h
    have he := congrArg (sym n) h
    rw [hf, hf] at he
    apply sym_injective hn
    apply IsometryEquiv.ext
    intro z
    obtain ⟨w,rfl⟩ := g.surjective z
    exact congrArg (fun h : Iso => h w) he
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),hf⟩

end Poly.Common
