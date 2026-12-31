module

public import Poly.SignedFlowSector

@[expose] public section

/-! A single auxiliary vertex for each point in the working disk.
Use any reachable representative in the polygon after moving the point
back to the initial sector. Selection uses a fixed finite table, so the
particular folding map itself need not be piecewise affine. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex
open scoped Classical

variable {n p q k R : ℕ} {M : ℝ} (G : Graph n p q)

def chooseOffset (k : ℕ) (z : ℂ) : G.disk k :=
  pick ⟨0,G.disk_zero _⟩ (fun d => z+d.val ∈ frame n 1)

theorem choose_cost (k : ℕ) : Cost ((2*n+1)^k*(n*3)) (G.chooseOffset k) := by
  have h := Cost.family (fun d : G.disk k => (cost_frame G.hn one_ne_zero).shift d.val)
  rw [Fintype.card_coe] at h
  exact (h.mono (Nat.mul_le_mul_right _ (G.card_disk k))).derive
    (fun _ _ e => congrArg (pick (⟨0,G.disk_zero _⟩ : G.disk k)) e)

variable [NeZero n] [NeZero p]

def anchor (k : ℕ) (z : ℂ) : Node p q :=
  let r := angle n z
  (rot r*(G.chooseOffset k (rot (-r)*z)).val,G.src r)

def merge (k : ℕ) : Fn →+ Charge p q := carry (G.disk k) (G.anchor k)

def anchorCost (n k : ℕ) := n*n + n*((2*n+1)^k*(n*3))

theorem anchor_cost (k : ℕ) : Cost (anchorCost n k) (G.anchor k) := by
  have h := Cost.family (fun r : Fin n => (G.choose_cost k).pre (rot (-r)) 0)
  simp only [Fintype.card_fin,add_zero] at h
  apply ((angle_cost n).pair h).derive
  intro x y e
  rw [Prod.mk.injEq] at e
  simp only [anchor,e.1,congrFun e.2 (angle n y)]

theorem anchor_disk (k : ℕ) (z : ℂ) : (G.anchor k z).1 ∈ G.disk k :=
  disk_rot _ (G.chooseOffset k _).property

theorem anchor_rot [NeZero q] (k : ℕ) (r : Fin n) {x : ℂ} (hx : unique n x) :
    G.anchor k (rot r*x) = (rot r*(G.anchor k x).1,G.turn r (G.anchor k x).2) := by
  have h : rot (-(r+angle n x))*(rot r*x) = rot (-(angle n x))*x := by
    rw [← mul_assoc,← rot_add,show -(r+angle n x)+r = -(angle n x) by abel]
  simp only [anchor,angle_rot hx,h,rot_add r (angle n x),G.turn_src,mul_assoc]

variable {G} [NeZero q] (H : G.Folding M k R)

include H in
theorem Folding.anchor_inside {x : ℂ} (hx : ‖x‖ ≤ M) :
    x+(G.anchor k x).1 ∈ G.area (G.anchor k x).2 := by
  let r := angle n x
  let y := rot (-r)*x
  have hy : ‖y‖ ≤ M := by simpa only [y,norm_mul,rot_norm,one_mul] using hx
  have hh : ∃ d : G.disk k, y+d.val ∈ frame n 1 :=
    by
      obtain ⟨d,hd,h⟩ := H.near y hy
      exact ⟨⟨d,hd⟩,h⟩
  have he : y+(G.chooseOffset k y).val ∈ frame n 1 :=
    pick_spec (⟨0,G.disk_zero _⟩ : G.disk k) hh
  have h := rotate_frame r he
  have hr : rot r*y=x := by unfold y; rw [rot_neg,mul_inv_cancel_left₀ (rot_ne r)]
  rw [mul_add,hr] at h
  exact h

end Poly.Signed.Flow.Graph
