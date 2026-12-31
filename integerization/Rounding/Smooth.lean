module

public import Rounding.Lift
public import Rounding.LiftLinks
public import Rounding.Average
public import Rounding.Shift

@[expose] public section

/-! Decomposition of a bounded circulation with small averaged moments.
The remainder is a circulation in the enlarged window. Its difference
from the original update is packed into short local circulations. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {d : ℕ} (G : Graph V E)

private theorem bal_remainder {s S : Finset E} {z u : E → ℝ}
    (hs : s ⊆ S) (hb : G.Bal s z)
    (h : G.Bal S (fun e => (if e ∈ s then z e else 0) - u e)) : G.Bal S u := by
  intro p
  have hp := h p
  simp only [sub_mul, Finset.sum_sub_distrib] at hp
  rw [← sub_eq_zero.mp hp, ← Finset.sum_subset hs]
  · refine Eq.trans ?_ (hb p)
    exact Finset.sum_congr rfl fun e he => by rw [ite_eq_left he]
  · intro e _ he
    rw [ite_eq_right he, zero_mul]

theorem smooth_change (s S : Finset E) (π : V → Grid d) (rep : Grid d → V) (B N r : ℕ)
    (z : E → ℝ) {M η : ℝ} (hd : 2 ≤ d) (hB : 1 ≤ B) (hr : B ≤ r)
    (hm : 0 ≤ M) (hη : 0 ≤ η) (hz : ∀ e ∈ s, |z e| ≤ M) (hbal : G.Bal s z)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (hdst : ∀ e ∈ s, π (G.dst e) ∈ box (0 : Grid d) N)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hlink : ∀ x y, π y ∈ box (π x) 1 → G.Link x y B)
    (hrep : ∀ z, π (rep z) = z)
    (hbig : ∀ e, π (G.src e) ∈ box 0 (N+2*r+B+B^2) → e ∈ S)
    (hspan : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B)
    (hsmall : ∀ (x : Grid d) (j : Fin d),
      |∑ v ∈ box (0 : Grid d) r, G.moment s π r z (x+v) j| ≤ η * (vol d r : ℝ)^2) :
    ∃ u : E → ℝ, (∀ a ∈ S, |u a| ≤ avgConst B d M * (η + 1/(r : ℝ))) ∧
      G.Bal S u ∧ G.Packed S π (shiftRadius B d) (shiftConst B d M * ((r : ℝ)+1))
        (fun a => (if a ∈ s then z a else 0) - u a) := by
  have hs : s ⊆ S := by
    intro e he
    apply hbig
    exact mem_box.mpr fun i => (mem_box.mp (hsrc e he) i).trans (by omega)
  obtain ⟨T, hT, hc, hstep⟩ :=
    G.lift_links S π rep B N r hd hB hlink hrep hbig hspan
  obtain ⟨U, hU, hdU, hL⟩ :=
    G.exists_lift s S π rep B N r T hd hB hsrc (fun e _ => hspan e) hT
  have hp := G.shift_packed s S π rep B N r (G.lifted π B U T) z hd hB hm hs hz hbal
    hsrc hdst (fun e _ => hspan e) hf hL hc hstep
  exact ⟨smooth s r z (G.lifted π B U T),
    G.smooth_le s S π B N r U T z hd hB hr hm hη hz hsrc hf hU hdU
      (fun x hx j => (hT x hx j).2) hsmall,
    G.bal_remainder hs hbal hp.bal, hp⟩

end Rounding.Graph
