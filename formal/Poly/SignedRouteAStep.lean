module

public import Poly.SignedRouteAFold

@[expose] public section

/-! Lift the elementary small moves to the square quotient, composing
a fresh fold after each letter. Then lift arbitrary original walks
between their representatives with a uniform length multiplier. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex

variable {n p q L N h : ℕ} [NeZero p] [NeZero q] {G : Graph n p q}
variable {ρ t : ℝ} {a d x y z : ℂ} {u v : Node p q}

namespace Square

theorem letter (hρ : 0 < ρ) (ha : a ≠ 0) (hu : G.localMove ρ a)
    (hv : G.localMove ρ (I*a)) (hd : G.localMove ρ d) (x : ℂ) :
    G.Travel (6+foldCost ρ a) (rep a x) (rep a (x+d)) := by
  have hx := (rep_norm a x).trans (mul_le_mul_of_nonneg_left hu.1 (by norm_num))
  have he : G.Travel 6 (rep a x) (rep a x+d) := hd.2 _ (by linarith)
  have hy : ‖rep a x+d‖ ≤ 2*ρ := (norm_add_le ..).trans (by linarith [hd.1])
  have h := he.append (fold hρ ha hu hv hy)
  rwa [rep_add ha] at h

theorem walk_word (hρ : 0 < ρ) (ha : a ≠ 0) (hu : G.localMove ρ a)
    (hv : G.localMove ρ (I*a)) (w : List ℂ) (hw : ∀ d ∈ w, G.localMove ρ d) (x : ℂ) :
    G.Travel (w.length*(6+foldCost ρ a)) (rep a x) (rep a (x+w.sum)) := by
  induction w generalizing x with
  | nil => simpa using Travel.refl G (rep a x)
  | cons d w ih =>
    have h₁ := letter hρ ha hu hv (hw d (List.mem_cons_self ..)) x
    have h₂ := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)) (x+d)
    rw [List.length_cons,Nat.succ_mul,add_comm (w.length*_),List.sum_cons,← add_assoc]
    exact h₁.append h₂

def unitCost (ρ t : ℝ) (h : ℕ) := h*(6+foldCost ρ (basis t h))

theorem unit_step (hρ : 0 < ρ) (ht : 0 < t) (hh : 1 < h) (hs : G.Small ρ t h)
    (x : ℂ) (i : Fin n) : G.Travel (unitCost ρ t h)
      (rep (basis t h) x) (rep (basis t h) (x+G.step i)) := by
  obtain ⟨w,hw,hd,he⟩ := hs.word i
  rw [← he]
  exact (walk_word hρ (basis_ne ht hh) hs.first hs.second w hd x).mono
    (Nat.mul_le_mul_right _ hw)

private theorem project_edge {r : ℂ → ℂ}
    (h : ∀ x i, G.Travel N (r x) (r (x+G.step i))) (e : G.Edge {0} u v) :
    G.Travel N (r u.1) (r v.1) := by
  cases e with
  | forward i d _ => exact h d i
  | backward i d _ => exact (h d i).symm

theorem project_walk {r : ℂ → ℂ}
    (h : ∀ x i, G.Travel N (r x) (r (x+G.step i))) (hw : G.Walk {0} L u v) :
    G.Travel (L*N) (r u.1) (r v.1) := by
  induction hw with
  | nil => simpa using Travel.refl G _
  | snoc _ e ih =>
    rw [Nat.succ_mul]
    exact ih.append (project_edge h e)

end Square

end Poly.Signed.Flow.Graph
