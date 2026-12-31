module

public import Rounding.CutCount

@[expose] public section

/-! The core cut estimate of the integerization lemma. The maximum-norm
grid allows simultaneous unit steps in different coordinates. Hence a
walk has at most 2L+1 possible marked times, independently of d. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} (G : Graph V E)

private theorem min_bound {x y c d B L : ℕ}
    (hv : (2*L+1)^d ≤ x+y)
    (hp : x*y ≤ B^2 * (c * ((2*L+1) * ((2*B^2+1)^d * (2*(2*L)+1)^d)))) :
    min x y ≤ cutFactor B d * (2*L+1) * c := by
  have hvol : (2*(2*L)+1)^d ≤ 2^d * (2*L+1)^d := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*L+1)^d by positivity)
  calc
    _ ≤ min x y * (x+y) := Nat.mul_le_mul_left _ hv
    _ ≤ y*x + x*y := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_right _ _))
        (Nat.mul_le_mul_right _ (min_le_left _ _))
    _ = 2*(x*y) := by ring
    _ ≤ 2*(B^2 * (c * ((2*L+1) * ((2*B^2+1)^d * (2^d * (2*L+1)^d))))) := by
      apply Nat.mul_le_mul_left
      apply hp.trans
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hvol)))
    _ = _ := by unfold cutFactor; ring

/-- The bound is expressed in terms of the number of reference edges.
No simplicity or finiteness assumption on the ambient graph is needed. -/
theorem expansion_nat {d L B : ℕ} (π : V → Grid d) (q : Finset V) (a : Finset E)
    (hbox : q.image π = box (0 : Grid d) L)
    (hfib : ∀ z : Grid d, (q.filter (fun x => π x = z)).card ≤ B)
    (U : Set V)
    (hlift : ∀ x ∈ q, ∀ y ∈ q, π y ∈ box (π x) 1 →
      x ∈ U → y ∉ U → ∃ e ∈ a, G.Cross U e ∧ π (G.src e) ∈ box (π x) (B^2)) :
    min (q.filter (· ∈ U)).card (q.filter (· ∉ U)).card ≤
      cutFactor B d * (2*L+1) * (a.filter (G.Cross U)).card := by
  apply min_bound _ (Cut.count_pairs hbox hfib hlift)
  rw [Finset.card_filter_add_card_filter_not]
  have h : (q.image π).card ≤ q.card := Finset.card_image_le
  rwa [hbox,card_box] at h

theorem expansion {d L B : ℕ} (π : V → Grid d) (q : Finset V) (a : Finset E)
    (hbox : q.image π = box (0 : Grid d) L)
    (hfib : ∀ z : Grid d, (q.filter (fun x => π x = z)).card ≤ B)
    (hlift : ∀ U : Set V, ∀ x ∈ q, ∀ y ∈ q, π y ∈ box (π x) 1 →
      x ∈ U → y ∉ U → ∃ e ∈ a, G.Cross U e ∧ π (G.src e) ∈ box (π x) (B^2)) :
    G.Expansion q a ((cutFactor B d : ℝ) * (2*(L:ℝ)+1)) := by
  intro U
  exact_mod_cast G.expansion_nat π q a hbox hfib U (hlift U)

end Rounding.Graph
