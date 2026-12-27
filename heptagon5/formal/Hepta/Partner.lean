/- The extraction from a common marked point adapts the initial argument of
   dtq1997/polygon-dissection RegThree/Transfer.lean, Apache-2.0, see NOTICE.
   We retain the actual relative motion and separate its two parities. -/
module
public import Hepta.Transfer

@[expose] public section
noncomputable section
namespace Hepta.Layout
open Set Complex
open scoped ComplexConjugate

variable {n : ℕ} (L : Layout n)

/-- An actual relative placement, not just equality up to a symmetry of the tile. -/
def HasRotation : Prop := ∃ (i j : Fin 5) (u : Circle), i ≠ j ∧ u ^ n = 1 ∧ u ≠ 1 ∧
  ∀ z, L.rel i j z = (u : ℂ) * z

def HasReflection : Prop := ∃ (i j : Fin 5) (u : Circle), i ≠ j ∧ u ^ n = 1 ∧
  ∀ z, L.rel i j z = (u : ℂ) * conj z

theorem rel_nontrivial {i j : Fin 5} (hne : i ≠ j) : ¬∀ z, L.rel i j z = z := by
  intro he
  have eq := L.rel_part i j
  simp only [show (⇑(L.rel i j)) = id from funext he, image_id] at eq
  obtain ⟨w, hw⟩ : (interior (L.part i)).Nonempty := by
    rw [part, ← iso_int]
    exact L.thick.image _
  exact disjoint_left.mp (L.apart hne) hw (show w ∈ interior (L.part j) by rw [← eq]; exact hw)

theorem partner (hn : 5 ≤ n) : L.HasRotation ∨ L.HasReflection := by
  by_contra nope
  apply force n hn L
  intro i j z _ hc hi hj
  by_contra hij
  have h0 : L.rel i j 0 = 0 := by
    change L.f j (L.center i) = 0
    rw [hc,center,IsometryEquiv.apply_symm_apply]
  obtain ⟨x,b,h⟩ := iso_form (L.rel i j)
  simp only [h0,zero_add] at h
  have hh := h (L.f i z)
  rw [rel,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply] at hh
  have e : (if b then conj (L.f i z) else L.f i z)^n = 1 := by
    have h' : L.f i z ^ n = 1 := Eq.trans hi (one_pow _)
    split <;> simp [← map_pow,h']
  have hx : x^n = 1 := by
    have h' : L.f j z ^ n = 1 := Eq.trans hj (one_pow _)
    rw [hh,mul_pow,e,mul_one] at h'
    exact Circle.ext (by rw [Circle.coe_pow,Circle.coe_one]; exact h')
  apply nope
  cases b
  · left
    refine ⟨i, j, x, hij, hx, ?_, h⟩
    rintro rfl
    exact L.rel_nontrivial hij (by simpa using h)
  · exact .inr ⟨i,j,x,hij,hx,h⟩

end Hepta.Layout
namespace Hepta

/-- First unconditional reduction for the original Euclidean problem. -/
theorem heptagon_partner (H : Five 7) :
    ∃ L : Layout 7, L.HasRotation ∨ L.HasReflection := by
  obtain ⟨L⟩ := H.layout (by decide)
  exact ⟨L, L.partner (by decide)⟩
end Hepta
