module

public import Rounding.Pairing
public import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! Expand representative pair currents over the finite symmetry group.
For either endpoint of a star, the unique pairing contributes one unit.
The other currents have zero total there, including at intermediate vertices. -/

@[expose] public section
noncomputable section
namespace Rounding.Pattern.Symmetry.Pairing
open scoped Classical

private theorem row {I L Q : Type} [Fintype I] [Fintype Q]
    (layer : I → L) (a : L) (v : I → Q → ℝ) {p : Q → Prop} [DecidablePred p]
    (hp : ∃! q, p q)
    (hv : ∀ q, (∑ i, if layer i = a then v i q else 0) = if p q then 1 else 0) :
    (∑ i, if layer i = a then (∑ q, v i q) else 0) = 1 := by
  obtain ⟨r,hr,hu⟩ := hp
  rw [← Finset.sum_filter,Finset.sum_comm,Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [Finset.sum_filter,hv,ite_eq_left hr]
  · intro q _ hq
    rw [Finset.sum_filter,hv,ite_eq_right (mt (hu q) hq)]

variable {Γ : AddSubgroup ℂ} {I S T J H : Type} [Fintype I] [Fintype J] [Group H] [Fintype H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D}

theorem expand (A : sym.Pairing J) (u : J → I → ℂ → ℝ)
    (hu : ∀ j, P.PairCurrent D (A.U j) (A.s j) (A.t j) (A.b j) (u j)) :
    ∃ f : I → ℂ → ℝ, P.UnitFlow D f ∧ (∀ i, Piecewise D (f i)) ∧
      (∀ i, ∀ x ∈ D, ∃ k : ℤ, f i x = k) ∧
      (∀ i, ∀ x ∈ D, ∀ h : H, f (h • i) (sym.move h (.inl (P.src i)) x) = f i x) := by
  let w (i : I) (x : ℂ) (q : J × H) := u q.1 (q.2⁻¹ • i) (sym.move q.2⁻¹ (.inl (P.src i)) x)
  refine ⟨fun i x => ∑ q, w i x q, ⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i x hx hi
    apply Finset.sum_eq_zero
    exact fun q _ => (hu q.1).illegal _ _ ((sym.move_stable q.2⁻¹ (.inl (P.src i)) x).mpr hx)
      (mt (sym.legal q.2⁻¹ i x hx).mp hi)
  · intro s x hx hs
    refine row P.src s (fun i => w i x) (A.out s x hx hs) ?_
    rintro ⟨j,h⟩
    have hrow := (hu j).out (h⁻¹ • s) (sym.move h⁻¹ (.inl s) x)
      ((sym.move_stable h⁻¹ (.inl s) x).mpr hx)
    simp only [inv_smul_eq_iff] at hrow
    apply Eq.trans _ hrow
    apply Fintype.sum_equiv (MulAction.toPerm h⁻¹)
    intro i
    simp only [w,MulAction.toPerm_apply,sym.src,smul_left_cancel_iff]
    split
    · rename_i hi
      rw [hi]
    · rfl
  · intro t y hy ht
    refine row P.dst t (fun i => w i (y - (P.v i : ℂ))) (A.inp t y hy ht) ?_
    rintro ⟨j,h⟩
    have hrow := (hu j).inp (h⁻¹ • t) (sym.move h⁻¹ (.inr t) y)
      ((sym.move_stable h⁻¹ (.inr t) y).mpr hy)
    simp only [inv_smul_eq_iff] at hrow
    apply Eq.trans _ hrow
    apply Fintype.sum_equiv (MulAction.toPerm h⁻¹)
    intro i
    simp only [w,MulAction.toPerm_apply,sym.dst,smul_left_cancel_iff,sym.move_back]
    split
    · rename_i hi
      rw [hi]
    · rfl
  · intro i
    have hp (q : J × H) : Piecewise D (fun x => w i x q) :=
      ((hu q.1).tests (q.2⁻¹ • i)).comp_affine
        (sym.move q.2⁻¹ (.inl (P.src i))).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
        (fun x hx => (sym.move_stable q.2⁻¹ (.inl (P.src i)) x).mpr hx)
    unfold Piecewise at hp
    choose s hs using hp
    refine ⟨Finset.univ.biUnion s,?_⟩
    intro x hx y hy e
    exact Finset.sum_congr rfl fun q hq => hs q x hx y hy fun l hl =>
      e l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩)
  · intro i x hx
    have hint (q : J × H) : ∃ k : ℤ, w i x q = k :=
      (hu q.1).integer _ _ ((sym.move_stable q.2⁻¹ (.inl (P.src i)) x).mpr hx)
    choose k hk using hint
    refine ⟨∑ q, k q,?_⟩
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun q _ => hk q
  · intro i x _ h
    symm
    apply Fintype.sum_equiv ((Equiv.refl J).prodCongr (Equiv.mulLeft h))
    rintro ⟨j,k⟩
    change u j (k⁻¹ • i) (sym.move k⁻¹ (.inl (P.src i)) x) =
      u j ((h*k)⁻¹ • h • i)
        (sym.move (h*k)⁻¹ (.inl (P.src (h • i))) (sym.move h (.inl (P.src i)) x))
    rw [← mul_smul,sym.src,← actTag_inl,← sym.move_mul,mul_inv_rev,mul_assoc,
      inv_mul_cancel,mul_one]

end Rounding.Pattern.Symmetry.Pairing
