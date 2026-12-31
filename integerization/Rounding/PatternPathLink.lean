module

public import Rounding.PatternPathBasic

@[expose] public section

/-! Transfer paths with the same sequence of labels and offsets between two base points. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {d B n m : ℕ} {z z' : ℂ} {P : Pattern Γ I S T}


namespace Agree

/-- Every forward edge is tested at the current offset. A backward edge
must be tested one step farther out, at its original source. -/
theorem link (h : P.Agree z z' (m+n)) {x y : P.V z} {x' y' : P.V z'}
    (hx : x.val = x'.val) (hy : y.val = y'.val) (hm : x.val.2 ∈ P.steps m)
    (hw : (P.graph z).Link x y n) : (P.graph z').Link x' y' n := by
  induction n generalizing m x x' with
  | zero =>
    rw [Graph.Link] at hw ⊢
    exact Subtype.ext (hx.symm.trans ((congrArg Subtype.val hw).trans hy))
  | succ n ih =>
    have hh : P.Agree z z' (m+1+n) := h.mono (by omega)
    rw [Graph.Link] at hw ⊢
    rcases hw with rfl|⟨e,⟨rfl,ht⟩|⟨rfl,ht⟩⟩
    · exact .inl (Subtype.ext (hx.symm.trans hy))
    · change e.val.2 ∈ P.steps m at hm
      have he := P.steps_mono (show m ≤ m+(n+1) by omega) hm
      let e' : P.E z' := ⟨e.val,(h.legal _ he _).mp e.property⟩
      refine .inr ⟨e',.inl ⟨Subtype.ext hx,?_⟩⟩
      exact ih hh (x := (P.graph z).dst e) rfl (add_mem_steps hm e.val.1) ht
    · change e.val.2 + P.v e.val.1 ∈ P.steps m at hm
      have he := sub_mem_steps hm e.val.1
      rw [add_sub_cancel_right] at he
      have he' := P.steps_mono (show m+1 ≤ m+(n+1) by omega) he
      let e' : P.E z' := ⟨e.val,(h.legal _ he' _).mp e.property⟩
      refine .inr ⟨e',.inr ⟨Subtype.ext hx,?_⟩⟩
      exact ih hh (x := (P.graph z).src e) rfl he ht

theorem link_iff (h : P.Agree z z' (m+n)) {x y : P.V z} {x' y' : P.V z'}
    (hx : x.val = x'.val) (hy : y.val = y'.val) (hm : x.val.2 ∈ P.steps m) :
    (P.graph z).Link x y n ↔ (P.graph z').Link x' y' n :=
  ⟨h.link hx hy hm,h.symm.link hx.symm hy.symm (by rwa [← hx])⟩

theorem rooted (h : P.Agree z z' n) {x y : P.V z} {x' y' : P.V z'}
    (hx : x.val = x'.val) (hy : y.val = y'.val) (h₀ : x.val.2 = 0) :
    (P.graph z).Link x y n ↔ (P.graph z').Link x' y' n :=
  (h.mono (show 0+n ≤ n by omega)).link_iff hx hy (by rw [h₀]; exact P.zero_mem_steps _)

end Agree
end Rounding.Pattern
