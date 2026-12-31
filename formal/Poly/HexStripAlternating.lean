module

public import Poly.HexStripColor

@[expose] public section

/-! How the alternating signs transform under translations and
reflections of a strip. -/
noncomputable section
namespace Poly.HexStrip.Rows

theorem β_cases (x : ℤ) : β x = 0 ∨ β x = 1 := by unfold β; omega
theorem χ_cases (x : ℤ) : χ x = 1 ∨ χ x = -1 := by unfold χ β; omega

private theorem even_move {u d e : ℤ} (hu : Even u) (he : e = 1 ∨ e = -1)
    (hv : Even (u+e*d)) : Even d ∧ χ (u+e*d) = χ u * χ d := by
  rw [Int.even_iff] at hu hv ⊢
  rcases he with rfl|rfl <;> rcases β_cases u with h|h <;>
    unfold χ <;> rw [h] <;> unfold β at * <;> omega

private theorem even_sum {a b : ℤ} (ha : Even a) (hb : Even b) :
    χ (a+b) = χ a * χ b := by
  rw [Int.even_iff] at ha hb
  rcases β_cases a with h|h <;> unfold χ <;> rw [h] <;> unfold β at * <;> omega

private theorem odd_move {u d e : ℤ} (hu : Odd u) (he : e = 1 ∨ e = -1)
    (hv : Even (u+e*d)) : e * χ (u+e*d) = -χ u * χ d := by
  rw [Int.odd_iff] at hu
  rw [Int.even_iff] at hv
  rcases he with rfl|rfl <;> rcases β_cases u with h|h <;>
    unfold χ <;> rw [h] <;> unfold β at * <;> omega

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

namespace EvenData
variable (E : EvenData D)

/-- Distances signed by the order along the prototype, measured
relative to the marked endpoint. -/
def distMark (c : Dir) (t : ℕ) :=
  E.toLattice.distance c t - E.toLattice.distance c E.mark

def around (t : ℕ) := E.distMark 1 t + E.distMark 3 t

theorem relative (s : Fin k) (t : ℕ) (ht : t ≤ m) (c : Dir) :
    D.pos s t (R.axisOf s c) = D.pos s E.mark (R.axisOf s c) +
      R.walkSign s c * E.distMark c t := by
  rw [E.toLattice.pos s t ht,E.toLattice.pos s E.mark E.mark_le,distMark]
  ring

theorem cross_pair (s : Fin k) (x : Vec) : cross x (R.axis s) =
    χ (x (R.axisOf s 1)) * χ (x (R.axisOf s 3)) := by
  rcases R.axisOf_pair s with ⟨h,e⟩|⟨h,e⟩
  · rw [cross,h,e,show R.axis s - 1 = R.axis s + 3 from
      (show ∀ i : Dir, i-1 = i+3 by decide) _]
  · rw [cross,h,e,show R.axis s - 1 = R.axis s + 3 from
      (show ∀ i : Dir, i-1 = i+3 by decide) _,mul_comm]

theorem cross_ratio (s : Fin k) (t : ℕ) (ht : t ≤ m)
    (he : ∀ j, adj (R.axis s) j → Even (D.pos s t j)) :
    cross (D.pos s t) (R.axis s) =
      cross (D.pos s E.mark) (R.axis s) * χ (E.around t) := by
  have hp (c : Dir) (hc : c = 1 ∨ c = 3) := he _ (R.axisOf_adj s hc)
  have h1 := hp 1 (Or.inl rfl)
  have h3 := hp 3 (Or.inr rfl)
  rw [E.relative s t ht] at h1 h3
  obtain ⟨e1,b1⟩ := even_move (E.mark_adj s (R.axisOf_adj s (Or.inl rfl)))
    (R.walkSign_cases s 1) h1
  obtain ⟨e3,b3⟩ := even_move (E.mark_adj s (R.axisOf_adj s (Or.inr rfl)))
    (R.walkSign_cases s 3) h3
  rw [cross_pair,cross_pair,E.relative s t ht,E.relative s t ht,b1,b3,around,even_sum e1 e3]
  ring

theorem opposite_sign (s : Fin k) (t : ℕ) (ht : t ≤ m) (he : Even (D.pos s t (R.axis s + 2))) :
    R.sense s * χ (D.pos s t (R.axis s + 2)) =
      -turnSign (R.axis s) (R.axis s + 2) *
      χ (D.pos s E.mark (R.axis s + 2)) * χ (E.distMark 2 t) := by
  have h := E.relative s t ht 2
  rw [R.axisOf_two] at h
  rw [h] at he ⊢
  have e := odd_move (E.mark_odd s) (R.walkSign_cases s 2) he
  rw [walkSign,R.axisOf_two] at e ⊢
  unfold turnSign at e ⊢
  split at e <;> rename_i hh
  · rw [ite_eq_left hh]
    linear_combination e
  · rw [ite_eq_right hh]
    linear_combination -e

end EvenData
end Poly.HexStrip.Rows
