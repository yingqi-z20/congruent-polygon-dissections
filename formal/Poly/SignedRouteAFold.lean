module

public import Poly.SignedRouteARep

@[expose] public section

/-! Walk along the two grid axes, never leaving the region on which
the two local moves are available. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex

variable {n p q L N : ℕ} [NeZero p] [NeZero q] {G : Graph n p q}
variable {ρ : ℝ} {a d x y z : ℂ}

def Travel (G : Graph n p q) (L : ℕ) (x y : ℂ) : Prop :=
  ∃ l ≤ L, G.Walk {0} l (x,.inl 0) (y,.inl 0)

namespace Travel

theorem refl (G : Graph n p q) (x : ℂ) : G.Travel 0 x x := ⟨0,le_rfl,.nil _⟩

theorem symm (h : G.Travel L x y) : G.Travel L y x := by
  obtain ⟨l,hl,hw⟩ := h
  exact ⟨l,hl,hw.symm⟩

theorem mono (h : G.Travel L x y) (hle : L ≤ N) : G.Travel N x y := by
  obtain ⟨l,hl,hw⟩ := h
  exact ⟨l,hl.trans hle,hw⟩

theorem append (h : G.Travel L x y) (h' : G.Travel N y z) : G.Travel (L+N) x z := by
  obtain ⟨l,hl,hw⟩ := h
  obtain ⟨m,hm,hv⟩ := h'
  exact ⟨_,Nat.add_le_add hl hm,hw.append hv⟩

end Travel

private theorem increment (h : G.localMove ρ a) (hd : d=a ∨ d=-a)
    (hx : ‖x‖ + ‖d‖ ≤ 6*ρ) : G.Travel 6 x (x+d) := by
  rcases hd with rfl|rfl
  · exact h.2 x (by linarith [norm_nonneg d])
  · have hv := h.2 (x + -a) ((norm_add_le _ _).trans hx)
    rw [neg_add_cancel_right] at hv
    exact Travel.symm hv

private theorem walk_nat (h : G.localMove ρ a) (hd : d=a ∨ d=-a)
    (j : ℕ) (hx : ‖x‖ + j * ‖d‖ ≤ 6*ρ) : G.Travel (j*6) x (x+(j:ℂ)*d) := by
  induction j with
  | zero => simpa using Travel.refl G x
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hx
    have h' := ih (by linarith [norm_nonneg d])
    have hu : ‖x+(j:ℂ)*d‖ + ‖d‖ ≤ 6*ρ := by
      have he := norm_add_le x ((j:ℂ)*d)
      rw [norm_mul,norm_natCast] at he
      linarith
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact h'.append (increment h hd hu)

theorem localMove.walk_int (h : G.localMove ρ a) (j : ℤ)
    (hx : ‖x‖ + (j.natAbs:ℝ)*‖a‖ ≤ 6*ρ) :
    G.Travel (j.natAbs*6) x (x+(j:ℂ)*a) := by
  obtain ⟨r,hr|hr⟩ := Int.eq_nat_or_neg j
  · subst j
    simp only [Int.natAbs_natCast,Int.cast_natCast] at hx ⊢
    exact walk_nat h (Or.inl rfl) r hx
  · subst j
    simp only [Int.natAbs_neg,Int.natAbs_natCast,Int.cast_neg,Int.cast_natCast,neg_mul] at hx ⊢
    simpa only [mul_neg] using
      walk_nat (x := x) h (Or.inr rfl) r (by rw [norm_neg]; exact hx)

namespace Square

def foldCost (ρ : ℝ) (a : ℂ) := height ρ a * 6 + height ρ a * 6

/-- The path from x uses the first axis. The path from its representative
uses the second. Their common endpoint has first coordinate reduced. -/
theorem fold (hρ : 0 < ρ) (ha : a ≠ 0) (hu : G.localMove ρ a)
    (hv : G.localMove ρ (I*a)) (hx : ‖x‖ ≤ 2*ρ) :
    G.Travel (foldCost ρ a) x (rep a x) := by
  obtain ⟨hi,hi'⟩ := ix_bound ha hx
  obtain ⟨hj,hj'⟩ := iy_bound ha hx
  have h₁ : ‖x‖ + ((-ix a x).natAbs:ℝ)*‖a‖ ≤ 6*ρ := by
    rw [Int.natAbs_neg]
    linarith [hu.1]
  have h₂ : ‖rep a x‖ + ((iy a x).natAbs:ℝ)*‖I*a‖ ≤ 6*ρ := by
    rw [norm_mul,norm_I,one_mul]
    linarith [rep_norm a x,hu.1]
  have hleft := hu.walk_int _ h₁
  have hright := hv.walk_int _ h₂
  rw [Int.natAbs_neg,Int.cast_neg,neg_mul,← sub_eq_add_neg] at hleft
  have e : rep a x + (iy a x:ℂ)*(I*a) = x - (ix a x:ℂ)*a := by rw [rep_formula ha,sub_add_cancel]
  rw [e] at hright
  exact (hleft.mono (Nat.mul_le_mul_right 6 hi)).append
    (hright.symm.mono (Nat.mul_le_mul_right 6 hj))

end Square

end Poly.Signed.Flow.Graph
