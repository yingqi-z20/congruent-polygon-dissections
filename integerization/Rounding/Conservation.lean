module

public import Rounding.Paste
public import Rounding.OneWindow

@[expose] public section
/-! Passage from the finite-window identity against arbitrary potentials
to the ordinary, pointwise divergence on a locally finite multigraph. -/

noncomputable section
namespace Rounding.Atlas
open scoped Classical
open Finset Graph

variable {V E : Type} {G : Graph V E} {d B L R : ℕ} {M ε : ℝ}
  {A : Atlas G d B} {z w f F : E → ℝ} {p : Size} {c : V}

theorem Local.conserved (h : A.Local R M z) : A.Conserved z := by
  intro v
  obtain ⟨S,u,hs,hp,hu⟩ := h v (A.star v)
  let b (x : V) : ℝ := if x = v then 1 else 0
  have hb : ∑ e ∈ S, u e * (b (G.src e) - b (G.dst e)) = 0 := by
    simpa only [neg_sub_neg] using hp.bal (fun x => - b x)
  rw [← Finset.sum_subset hs] at hb
  · refine Eq.trans ?_ hb
    exact Finset.sum_congr rfl fun e he => congrArg (· * (b (G.src e) - b (G.dst e))) (hu e he).symm
  · intro e _ he
    rw [A.mem_star] at he
    have hl : G.src e ≠ v := fun heq => he (.inl heq)
    have hr : G.dst e ≠ v := fun heq => he (.inr heq)
    simp [b,hl,hr]

theorem Conserved.add (h : A.Conserved z) (k : A.Conserved w) : A.Conserved (z+w) := by
  intro v
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h v, k v, zero_add]

theorem conserved_zero (A : Atlas G d B) : A.Conserved 0 := by
  intro v
  simp

/-- Here the entire window may be charged as one summand. This coarse
bound is used only for divergence, never in the next optimization. -/
theorem Updated.full (h : A.Updated L p ε c f F) (hf : Bounded B f)
    (hp : core B L+p.w ≤ outer B L) :
    G.Packed (A.edges c (outer B L)) (A.π c) (2 * outer B L) (2 * (B:ℝ)) (F-f) := by
  let S := A.edges c (outer B L)
  have hb : G.Bal S (F-f) := by
    intro u
    refine (Finset.sum_subset (A.edges_mono c hp) ?_).symm.trans (h.legal.2.1 u)
    intro e _ he
    simp only [Pi.sub_apply,h.legal.2.2.2 e he,sub_self,zero_mul]
  refine Packed.of_fintype (fun _ : Unit => F-f) (fun _ => hb) ?_ (by simp) ?_
  · intro _ e he e' he' _ _
    rw [mem_box]
    rw [mem_edges,mem_box] at he he'
    intro j
    have H := he j
    have H' := he' j
    simp only [abs_le] at H H' ⊢
    omega
  · intro e _
    simpa only [Fintype.sum_unique,Pi.sub_apply] using pair_abs (h.bounded e).2 (hf e).2

end Rounding.Atlas
