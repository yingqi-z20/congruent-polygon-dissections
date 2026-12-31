module

public import Poly.SignedFlowBalance

@[expose] public section

/-! Routing the actual layers and the auxiliary jumps through the
same anchors. A common step count suffices for all paths. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex Winding
open scoped Classical

def lengthBound (j k R : ℕ) := (j+k+k+2)*R

def testBound (n p q j k R : ℕ) := (3+(n*3+n*3+n)) +
  (Graph.anchorCost n k + (Graph.anchorCost n k + Graph.viewCost n p q (k+lengthBound j k R)))

def patchBound (n p q j k R : ℕ) := (testBound n p q j k R+1)^2 * lengthBound j k R

namespace Graph

variable {n p q j k R : ℕ} {M : ℝ} {G : Graph n p q}
variable [NeZero p] [NeZero q] (H : G.Folding M k R)

include H in
theorem Folding.route {D E : Finset ℂ} {K : Set ℂ} {a b : ℂ → Node p q}
    (hm : Tests (3+(n*3+n*3+n)) K) (ha : Cost (anchorCost n k) a)
    (hb : Cost (anchorCost n k) b)
    (h : ∀ x ∈ K, (a x).1 ∈ D ∧ (b x).1 ∈ E ∧ (a x).1 ∈ G.disk k ∧
      x+(a x).1 ∈ G.area (a x).2 ∧ x+(b x).1 ∈ G.area (b x).2 ∧
      (b x).1-(a x).1 ∈ G.disk (j+k+k)) :
    Sends G (testBound n p q j k R) (patchBound n p q j k R)
      (carry D a (chi K) - carry E b (chi K)) := by
  apply send_mask (k := k) (L := lengthBound j k R)
    (hm.pair (ha.pair (hb.pair (G.view_cost _))))
  intro x hx
  obtain ⟨hd,he,hd',hu,hv,hh⟩ := h x hx
  exact ⟨hd,he,hd',H.between _ _ _ hu hv hh⟩

variable [NeZero n]

include H in
theorem Folding.connector (hM : radiusRatio p q ≤ M) (j : ℕ) (c : Layer p q) :
    Sends G (testBound n p q j k R) (patchBound n p q j k R)
      (place (G.initial c) (0,c) - G.merge k (chi (G.initial c))) := by
  have hm : Tests (3+(n*3+n*3+n)) (G.initial c) := by
    apply Cost.mono _ (Nat.le_add_left _ _)
    apply ((G.area_tests c).pair (cost_wins (0:Fin n))).derive
    intro x y e
    simp only [Prod.mk.injEq] at e
    simp only [initial,mem_inter_iff,mem_ofPred_eq,e.1,e.2]
  let a : ℂ → Node p q := fun _ => (0,c)
  have ha : Cost (anchorCost n k) a := (Cost.const _).mono (Nat.zero_le _)
  rw [← carry_const (D := G.disk k) (a := a) (u := (0,c)) (K := G.initial c)
    (G.disk_zero _) (fun _ _ => rfl)]
  apply H.route hm ha (G.anchor_cost k)
  intro x hx
  have hz := G.anchor_disk k x
  exact ⟨G.disk_zero _,hz,G.disk_zero _,by rw [show (a x).1 = 0 from rfl,add_zero]; exact hx.1,
    H.anchor_inside ((G.area_bound c hx.1).trans hM),by
      rw [show (a x).1 = 0 from rfl,sub_zero]
      exact disk_mono hz (by omega)⟩

include H in
theorem Folding.connectors (hM : radiusRatio p q ≤ M) (j : ℕ) :
    Sends G (testBound n p q j k R) ((p+q)*patchBound n p q j k R)
      (G.start - G.merge k G.input) := by
  have h (c : Layer p q) : |G.sign c| ≤ 1 := by cases c <;> simp [sign]
  have he := Sends.sum Finset.univ (fun c _ => (H.connector hM j c).small (h c))
  simp only [Finset.card_univ,Layer,Fintype.card_sum,Fintype.card_fin,smul_sub,
    Finset.sum_sub_distrib,← map_zsmul,← map_sum] at he
  exact he

include H in
theorem Folding.jump {d : ℂ} (hd : d ∈ G.disk j) {K : Set ℂ} (hm : Tests 3 K)
    (hK : ∀ x ∈ K, ‖x‖ ≤ M ∧ ‖x+d‖ ≤ M) :
    Sends G (testBound n p q j k R) (patchBound n p q j k R)
      (G.merge k (chi K - translate d (chi K))) := by
  have hb : Cost (anchorCost n k) (nextAt (G.anchor k) d) := by
    apply ((G.anchor_cost k).shift d).derive
    intro x y e
    unfold nextAt
    rw [e]
  rw [map_sub,merge,carry_shift]
  apply H.route (hm.mono (Nat.le_add_right _ _)) (G.anchor_cost k) hb
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := hK x hx
  have h₁ := G.anchor_disk k x
  have h₂ := G.anchor_disk k (x+d)
  refine ⟨h₁,Finset.mem_image_of_mem _ h₂,h₁,H.anchor_inside hx₁,?_,?_⟩
  · simp only [nextAt,← add_assoc]
    exact H.anchor_inside hx₂
  · simpa only [nextAt,sub_eq_add_neg] using disk_add (disk_add hd h₂) (disk_neg h₁)

end Graph

end Poly.Signed.Flow
