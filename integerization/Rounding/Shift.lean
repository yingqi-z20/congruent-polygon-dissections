module

public import Rounding.ShiftStep

@[expose] public section

/-! The prescribed short lifts can be used in the twice-averaged update.
The change from the original flow is a finite sum of balanced local changes
of uniformly bounded diameter and congestion at most linear in r. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
open Shift

variable {V E : Type} {d : ℕ} (G : Graph V E)

/-- A single prescribed translation uses at most one initial replacement
and `2*r` simultaneous coordinate steps. -/
theorem shift_packed_at (s S : Finset E) (π : V → Grid d) (rep : Grid d → V) (B N r : ℕ)
    (L : E → Grid d → E → ℝ) (z : E → ℝ) {M : ℝ}
    (hm : 0 ≤ M) (hs : s ⊆ S) (hz : ∀ e ∈ s, |z e| ≤ M) (hbal : G.Bal s z)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (hdst : ∀ e ∈ s, π (G.dst e) ∈ box (0 : Grid d) N)
    (hspan : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hL : ∀ e ∈ s, ∀ t ∈ box (0 : Grid d) (2*r),
      G.Chain S (L e t) (rep (π (G.src e)+t)) (rep (π (G.dst e)+t)) ∧
      G.Near S π (π (G.src e)+t) (liftBound B d) (L e t))
    (hlink : ∀ x : V, π x ∈ box (0 : Grid d) N →
      ∃ w : E → ℝ, G.Chain S w x (rep (π x)) ∧ G.Near S π (π x) (liftBound B d) w)
    (hstep : ∀ u ∈ box (0 : Grid d) (N+2*r), ∀ v ∈ box u 1,
      ∃ w : E → ℝ, G.Chain S w (rep u) (rep v) ∧ G.Near S π u (liftBound B d) w)
    (t : Grid d) (ht : t ∈ box 0 (2*r)) :
    G.Packed S π (shiftRadius B d) (((2*r : ℕ)+1 : ℝ) * cost B d M)
      (fun a => (if a ∈ s then z a else 0) - ∑ e ∈ s, z e * L e t a) := by
  let w : E → ℝ := fun a => if a ∈ s then z a else 0
  let u : Grid d → E → ℝ := fun t a => ∑ e ∈ s, z e * L e t a
  have bound : liftBound B d+1 ≤ radius B d := by unfold radius; omega
  have h0 : G.Packed S π (shiftRadius B d) (cost B d M) (w - u 0) := by
    have h := exchange (S := S) id (fun v => rep (π v)) single (fun e => L e 0) 0
      hm hz hbal hsrc hdst hspan hf
    simp only [id_eq, add_zero] at h
    have hA (e) (he : e ∈ s) :
        G.Chain S (single e) (G.src e) (G.dst e) ∧
        G.Near S π (π (G.src e)) (radius B d) (single e) :=
      ⟨single_chain (hs he), single_near (by omega) e⟩
    have hF (e) (he : e ∈ s) :
        G.Chain S (L e 0) (rep (π (G.src e))) (rep (π (G.dst e))) ∧
        G.Near S π (π (G.src e)) (radius B d) (L e 0) := by
      have h' := hL e he 0 (self_box _ _)
      simp only [add_zero] at h'
      exact ⟨h'.1, near_extend h'.2 (self_box _ 1) bound⟩
    exact (h hA hF hlink).congr fun a _ => congrArg (· - u 0 a) (single_sum a)
  have step (x : Grid d) (hx : x ∈ box 0 (2*r)) (y : Grid d) (hy : y ∈ box 0 (2*r))
      (hxy : y ∈ box x 1) :
      G.Packed S π (shiftRadius B d) (cost B d M) (u x - u y) := by
    apply exchange (fun v => rep (π v+x)) (fun v => rep (π v+y))
      (fun e => L e x) (fun e => L e y) x hm hz hbal hsrc hdst hspan hf
    · intro e he
      have h := hL e he x hx
      exact ⟨h.1, near_extend h.2 (self_box _ 1) bound⟩
    · intro e he
      have h := hL e he y hy
      have hnear : π (G.src e)+y ∈ box (π (G.src e)+x) 1 := by
        simpa only [add_comm] using box_add hxy (π (G.src e))
      exact ⟨h.1, near_extend h.2 hnear bound⟩
    · intro v hv
      apply hstep _ (box_pair hv hx) _
      simpa only [add_comm] using box_add hxy (π v)
  exact iterate h0 step (2*r) le_rfl t ht

/-- The congestion constant and the diameter are independent of the averaging radius. -/
theorem shift_packed (s S : Finset E) (π : V → Grid d) (rep : Grid d → V) (B N r : ℕ)
    (L : E → Grid d → E → ℝ) (z : E → ℝ) {M : ℝ} (_hd : 2 ≤ d) (_hB : 1 ≤ B)
    (hm : 0 ≤ M) (hs : s ⊆ S) (hz : ∀ e ∈ s, |z e| ≤ M) (hbal : G.Bal s z)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (hdst : ∀ e ∈ s, π (G.dst e) ∈ box (0 : Grid d) N)
    (hspan : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hL : ∀ e ∈ s, ∀ t ∈ box (0 : Grid d) (2*r),
      G.Chain S (L e t) (rep (π (G.src e)+t)) (rep (π (G.dst e)+t)) ∧
      G.Near S π (π (G.src e)+t) (liftBound B d) (L e t))
    (hlink : ∀ x : V, π x ∈ box (0 : Grid d) N →
      ∃ w : E → ℝ, G.Chain S w x (rep (π x)) ∧ G.Near S π (π x) (liftBound B d) w)
    (hstep : ∀ u ∈ box (0 : Grid d) (N+2*r), ∀ v ∈ box u 1,
      ∃ w : E → ℝ, G.Chain S w (rep u) (rep v) ∧ G.Near S π u (liftBound B d) w) :
    G.Packed S π (shiftRadius B d) (shiftConst B d M * ((r : ℝ)+1))
      (fun a => (if a ∈ s then z a else 0) - smooth s r z L a) := by
  apply average (w := fun a => if a ∈ s then z a else 0)
    (u := fun t a => ∑ e ∈ s, z e * L e t a) r
  intro t ht
  refine (G.shift_packed_at s S π rep B N r L z hm hs hz hbal hsrc hdst hspan hf
    hL hlink hstep t ht).mono ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, shiftConst]
  linarith [cost_nonneg B d hm]

end Rounding.Graph
