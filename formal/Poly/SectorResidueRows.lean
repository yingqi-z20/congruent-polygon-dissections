module

public import Poly.SectorSample

@[expose] public section

/-!
# The remaining A cycles

Their three pointwise equations imply a domino equation. In the mixed
cases the two four-term sums agree. Their difference at x cancels the
difference at x-w, and the negative half-line is empty, so each difference
vanishes pointwise.
-/

noncomputable section
namespace Poly.Lift.Restrict

def rowA (G : Reading) (w : ℝ) (f : Bool) (p : Point) (U V : State) : ℕ :=
  (U.map fun a => term G w f p false (a.1,if a.2.1 = 0 then 0 else w,a.2.2)).sum +
  (V.map fun a => term G w f p true (a.1,if a.2.1 = 0 then 0 else w,a.2.2)).sum

namespace Residue

def Rows (G : Reading) (w : ℝ) (a b : Bool) := ∀ f p, target false f p →
    rowA G w f p firstA (middleA a b) = 1 ∧
    rowA G w f p (middleA a b) lastA = 1 ∧
    rowA G w f p lastA firstA = 1

def same (G : Reading) (f : Bool) (x y : ℝ) :=
  G f false false (x,y) + G f true true (x,y)

def opposite (G : Reading) (f : Bool) (x y : ℝ) :=
  G f false true (x,y) + G f true false (x,y)

def mass (G : Reading) (f : Bool) (x y : ℝ) :=
  G f false false (x,y) + G f true false (x,y)

variable {S : Table} {d : ℕ} {G : Reading} {a b f : Bool} {x y w : ℝ}

private theorem pair (hab : a ≠ b) (h : Rows G w a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y < 1) (f : Bool) :
    same G f x y + same G f (x-w) y =
    opposite G f x y + opposite G f (x-w) y := by
  have h₁ := (h f (x,y) ⟨hx,hy,hxy⟩).2.1
  have h₂ := (h (!f) (y,x) ⟨hy,hx,by rwa [add_comm]⟩).1
  cases a <;> cases b <;> try contradiction
  all_goals
    simp [same,opposite,rowA,firstA,middleA,lastA,term,pull,sample,shift] at h₁ h₂ ⊢
    omega

theorem empty (hr : Readings S d false G)
    (h : x < 0 ∨ 1-S.w < x+y) (f b t : Bool) : G f b t (x,y) = 0 := by
  by_contra hn
  have he := hr.valid f b t (x,y) hn
  exact h.elim he.1.not_gt he.2.2.not_gt

theorem balanced (hr : Readings S d false G) (hw : 0 < S.w)
    (hab : a ≠ b) (h : Rows G S.w a b) (hy : 0 ≤ y) (hxy : x+y < 1) (f : Bool) :
    same G f x y = opposite G f x y := by
  obtain ⟨n,hx⟩ := exists_nat_gt (x/S.w)
  rw [div_lt_iff₀ hw] at hx
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hx
    simp only [same,opposite,empty hr (Or.inl hx)]
  | succ n ih =>
    by_cases hx' : x < 0
    · simp only [same,opposite,empty hr (Or.inl hx')]
    rw [Nat.cast_succ] at hx
    have he := ih (x := x-S.w) (by linarith) (by linarith)
    exact Nat.add_right_cancel ((pair hab h (le_of_not_gt hx') hy hxy f).trans
      (congrArg (opposite G f x y + ·) he.symm))

theorem domino (hr : Readings S d false G) (hw : 0 < S.w)
    (h : Rows G S.w a b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y < 1) (f : Bool) :
    mass G f x y + mass G f (x-S.w) y +
    mass G (!f) y x + mass G (!f) (y-S.w) x = 1 := by
  obtain ⟨e₁,e₂,e₃⟩ := h f (x,y) ⟨hx,hy,hxy⟩
  obtain ⟨e₄,e₅,_⟩ := h (!f) (y,x) ⟨hy,hx,by rwa [add_comm]⟩
  have e₆ := fun he : a ≠ b => balanced hr hw he h hy hxy f
  have e₇ := fun he : a ≠ b => balanced hr hw he h hx (by rwa [add_comm] : y+x < 1) (!f)
  cases a <;> cases b <;>
    simp [same,opposite,mass,rowA,firstA,middleA,lastA,term,pull,sample,shift]
      at e₁ e₂ e₃ e₄ e₅ e₆ e₇ ⊢ <;> omega

end Residue
end Poly.Lift.Restrict
