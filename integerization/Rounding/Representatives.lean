module

public import Rounding.Pairing

@[expose] public section
/-! Pairing of orbit representatives by a piecewise layer motion plus a shift. -/
noncomputable section
namespace Rounding.Pattern.Symmetry
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T H J : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} {P : Pattern Γ I S T}

variable {sym : P.Symmetry H D}

structure Representatives (sym : P.Symmetry H D) (J : Type) where
  s : J → S
  t : J → T
  motion : J → H
  b : J → Γ
  U : J → Set ℂ
  tests : ∀ j, Piecewise D (fun x => x ∈ U j)
  ends : ∀ j x, x ∈ D → x ∈ U j →
    x ∈ P.source (s j) ∧ sym.move (motion j) (.inl (s j)) x + (b j:ℂ) ∈ P.target (t j)
  out : ∀ s' x, x ∈ D → x ∈ P.source s' →
    ∃! q : J × H, s' = q.2 • s q.1 ∧ sym.move q.2⁻¹ (.inl s') x ∈ U q.1
  inp : ∀ t' y, y ∈ D → y ∈ P.target t' →
    ∃! q : J × H, t' = q.2 • t q.1 ∧
      sym.move (motion q.1)⁻¹ (.inl (motion q.1 • s q.1))
        (sym.move q.2⁻¹ (.inr t') y - (b q.1:ℂ)) ∈ U q.1


/-- Once the image layer has been identified, the inverse motion
factors on the appropriate intermediate layer. -/
private theorem inverse_pair (sym : P.Symmetry H D) (h k : H) (s s' : S) (x : ℂ)
    (he : s' = h • k • s) :
    sym.move (h*k)⁻¹ (.inl s') x =
      sym.move k⁻¹ (.inl (k • s)) (sym.move h⁻¹ (.inl s') x) := by
  rw [mul_inv_rev,sym.move_mul,actTag_inl,he,inv_smul_smul]

def Representatives.rotate (A : sym.Representatives J) : sym.Pairing J where
  s j := A.motion j • A.s j
  t := A.t
  b := A.b
  U j := {x | sym.move (A.motion j)⁻¹ (.inl (A.motion j • A.s j)) x ∈ A.U j}
  tests j := by
    let h := (A.motion j)⁻¹
    let u : S ⊕ T := .inl (A.motion j • A.s j)
    exact (A.tests j).comp_affine
      ((sym.g h).toLinearEquiv.toLinearMap.toAffineMap +ᵥ AffineMap.const ℝ ℂ (sym.δ h u : ℂ))
      (fun x hx => (sym.move_stable h u x).mpr hx)
  ends j x hx hu := by
    have hm : sym.move (A.motion j)⁻¹ (.inl (A.motion j • A.s j)) x ∈ D :=
      (sym.move_stable _ _ _).mpr hx
    obtain ⟨hs,ht⟩ := A.ends j _ hm hu
    have h := (sym.layer (A.motion j) (.inl (A.s j)) _ hm).mpr hs
    have he := sym.move_mul (A.motion j) (A.motion j)⁻¹ (.inl (A.motion j • A.s j)) x
    rw [mul_inv_cancel,sym.move_one,actTag_inl,inv_smul_smul] at he
    rw [← he] at h ht
    exact ⟨h,ht⟩
  inp := A.inp
  out s x hx hs := by
    obtain ⟨⟨j,h⟩,⟨he,hm⟩,huniq⟩ := A.out _ _ hx hs
    refine ⟨(j,h * (A.motion j)⁻¹),?_,?_⟩
    · have he' : s = (h * (A.motion j)⁻¹) • A.motion j • A.s j := by
        rw [← mul_smul,inv_mul_cancel_right]
        exact he
      refine ⟨he',?_⟩
      change sym.move (A.motion j)⁻¹ (.inl (A.motion j • A.s j))
        (sym.move (h * (A.motion j)⁻¹)⁻¹ (.inl s) x) ∈ A.U j
      rw [← inverse_pair sym _ _ _ _ _ he',inv_mul_cancel_right]
      exact hm
    · rintro ⟨k,g⟩ ⟨hk,hg⟩
      have e : (k,g * A.motion k) = (j,h) := by
        apply huniq
        dsimp only
        rw [mul_smul,inverse_pair sym g (A.motion k) (A.s k) s x hk]
        exact ⟨hk,hg⟩
      cases e
      simp

end Rounding.Pattern.Symmetry
