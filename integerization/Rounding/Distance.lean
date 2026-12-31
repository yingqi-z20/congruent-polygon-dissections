module

public import Rounding.DistanceGrowth
public import Rounding.DistanceReach

@[expose] public section

/-! Directed distances for lemma E, §3 of `families/整数化.md`.
We use the stronger accounting in §4 of `decidability/整数化的统一尺度.md`:
a walk is finite, but only occurrences of core edges count towards the
bound. Parallel edges and both signs of the circulation are allowed. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
variable {V E : Type} (G : Graph V E)

/-- A uniform upper bound for the number of inner edges in a directed
walk between arbitrary core vertices. -/
theorem distance (q : Finset V) (s a : Finset E) (h : E → ℝ)
    {K M ε : ℝ} {B t : ℕ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε)
    (ht : q.card < 2^t)
    (hdeg : ∀ v : V, (s.filter (fun e => G.src e = v ∨ G.dst e = v)).card ≤ B)
    (hs : a ⊆ s) (hc : G.Expansion q a K)
    (hbal : G.Bal s h) (hup : ∀ e ∈ s, |h e| ≤ M) (hlo : ∀ e ∈ a, ε ≤ |h e|) :
    ∀ x ∈ q, ∀ y ∈ q, ∃ p : List E,
      (G.orient h).Walk (s.filter (fun e => h e ≠ 0)) x y p ∧
        G.count q p ≤ distanceBound K B M ε t := by
  intro x hx y hy
  let r := fun i => (G.reachedCore q s h x i).card
  have hm : Monotone r := Finset.card_mono.comp (G.reached_mono q s h x)
  have hu (i : ℕ) : r i ≤ q.card := Finset.card_filter_le _ _
  have step (i : ℕ) :
      min (r i) (q.card-r i) ≤ distanceBlock K B M ε * (r (i+1) - r i) := by
    let U := G.reached q s h x i
    have he : q.card - r i = (q.filter (· ∉ U)).card := by
      have he' : r i + (q.filter (· ∉ U)).card = q.card :=
        Finset.card_filter_add_card_filter_not (· ∈ U)
      omega
    rw [he]
    exact distance_block_bound hK hM hε (hc U) (G.exits_lower hs hbal hup hlo U)
      (G.exits_upper q s h x hdeg i)
  have hall : r (distanceBound K B M ε t) = q.card :=
    count_growth (Nat.succ_pos _) ht r hm hu (G.reached_start q s h x hx) step
  have eq : G.reachedCore q s h x (distanceBound K B M ε t) = q :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hall.ge
  exact (Finset.mem_filter.mp (eq.symm ▸ hy : y ∈ G.reachedCore q s h x
    (distanceBound K B M ε t))).2

end Rounding.Graph
