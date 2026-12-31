module

public import Poly.CommonTwoAxis

@[expose] public section

/-! The two-centre obstruction in terms of pairs of images. A point z is
admissible at q when one of a finite list of isometries sends both z and
its half-turn about q into the mother polygon. This gives a closed set
even when the prototype in a proposed covering is arbitrary. -/

noncomputable section
namespace Poly.TwoCenters
open Set Hepta Complex Filter
open scoped Topology
variable {n : ℕ} {w v z q p : ℂ} {G : Set Iso}

def admissible (n : ℕ) (q : ℂ) (g : Iso) : Set ℂ :=
  {z | g z ∈ frame n 1 ∧ g (q + q - z) ∈ frame n 1}

def patch (n : ℕ) (q : ℂ) (G : Set Iso) : Set ℂ :=
  ⋃ g ∈ G, admissible n q g

theorem admissible_closed (hn : 0 < n) (q : ℂ) (g : Iso) :
    IsClosed (admissible n q g) := by
  have h : IsClosed (frame n 1) := (crown_finite hn).isClosed_convexHull _
  exact (h.preimage g.continuous).inter (h.preimage
    (show Continuous (fun z => g (q + q - z)) by fun_prop))

theorem patch_closed (hn : 0 < n) (q : ℂ) (hf : G.Finite) :
    IsClosed (patch n q G) := hf.isClosed_biUnion fun g _ => admissible_closed hn q g

theorem patch_radius (hn : 0 < n) (hz : z ∈ patch n q G) :
    2 * dist z q ≤ Metric.diam (frame n 1) := by
  obtain ⟨g, _, hg⟩ := mem_iUnion₂.mp hz
  have h := Metric.dist_le_diam_of_mem (frame_bounded hn) hg.1 hg.2
  rw [g.dist_eq, dist_eq_norm, show z - (q + q - z) = 2 * (z - q) by ring,
    norm_mul, Complex.norm_ofNat, ← dist_eq_norm] at h
  exact h

/-- Equality in the diameter bound forces the centre to be the midpoint. -/
theorem patch_midpoint (hn : 0 < n) (hw : w ∈ patch n q G) (hv : v ∈ patch n q G)
    (hm : dist w v = Metric.diam (frame n 1)) : q + q = w + v := by
  have h₁ := patch_radius hn hw
  have h₂ := patch_radius hn hv
  rw [← hm, dist_eq_norm, dist_eq_norm] at h₁ h₂
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm,
    show w - v = (w - q) - (v - q) by ring, normSq_sub (w - q) (v - q)] at h₃ h₄
  have h₅ : normSq ((w - q) + (v - q)) = 0 := by
    apply le_antisymm _ (normSq_nonneg _)
    rw [normSq_add]
    linarith only [h₃, h₄]
  linear_combination -(normSq_eq_zero.mp h₅)

/-- Two sets covering an odd cycle of diameter endpoints cannot both
avoid containing two adjacent vertices of that cycle. -/
theorem diameter_pair (ho : Odd n) {U V : Set ℂ} (hc : frame n 1 ⊆ U ∪ V) :
    ∃ w ∈ crown n 1, ∃ v ∈ crown n 1, dist w v = Metric.diam (frame n 1) ∧
      ((w ∈ U ∧ v ∈ U) ∨ (w ∈ V ∧ v ∈ V)) := by
  let r := root n ^ (n / 2)
  have hr : r ^ n = 1 := root_pow_n ho.pos _
  have hv (i : ℕ) : r ^ i ∈ crown n 1 := by
    change (r ^ i) ^ n = 1 ^ n
    rw [← pow_mul, mul_comm, pow_mul, hr, one_pow, one_pow]
  have hu (i : ℕ) : r ^ i ∈ U ∪ V := hc (subset_convexHull ℝ _ (hv i))
  have hd (i : ℕ) : dist (r ^ i) (r ^ (i+1)) = Metric.diam (frame n 1) := by
    rw [pow_succ]
    exact far_corner_dist ho.pos (hv i)
  by_contra h
  have flip (i : ℕ) : r ^ i ∈ U ↔ r ^ (i+1) ∉ U := by
    constructor
    · exact fun hi hj => h ⟨_, hv i, _, hv (i+1), hd i, .inl ⟨hi, hj⟩⟩
    · intro hj
      by_contra hi
      exact h ⟨_, hv i, _, hv (i+1), hd i, .inr ⟨(hu i).resolve_left hi,
        (hu (i+1)).resolve_left hj⟩⟩
  have he (m : ℕ) : r ^ (2*m) ∈ U ↔ r ^ 0 ∈ U := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih, flip (2*m), flip (2*m+1), not_not, show 2*(m+1) = 2*m+1+1 by omega]
  obtain ⟨m, hm⟩ := ho
  have hf := (he m).symm.trans (flip (2*m))
  rw [← hm, hr, pow_zero] at hf
  exact not_iff_self hf.symm

/-- At a diameter endpoint, every isometry that can occur nearby also
works at the endpoint. The chord-placement alternative then sends the
half-turn of each nearby point back into the polygon. -/
private theorem no_patch_near (hn : 3 ≤ n) (ho : Odd n) (hf : G.Finite)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hm : dist w v = Metric.diam (frame n 1))
    (hq : q + q = w + v)
    (hc : ∀ᶠ z in 𝓝 w, z ∈ frame n 1 → z ∈ patch n q G) : False := by
  have hne : w ≠ v := dist_pos.mp (hm.symm ▸ frame_diam_pos (by omega : 1 < n))
  have hactive : ∀ᶠ z in 𝓝 w, ∀ g ∈ G, z ∈ admissible n q g → w ∈ admissible n q g := by
    apply (eventually_all_finite hf).mpr
    intro g _
    by_cases h : w ∈ admissible n q g
    · exact Eventually.of_forall fun _ _ => h
    · exact ((admissible_closed ho.pos q g).isOpen_compl.eventually_mem h).mono
        fun _ he hz => (he hz).elim
  apply no_local_turn hn ho hw hv hm
  filter_upwards [hactive, hc] with z hact hcov
  intro hz
  obtain ⟨g, hg, h⟩ := mem_iUnion₂.mp (hcov hz)
  have h₀ := hact g hg h
  have h₁ : g v ∈ frame n 1 := by simpa [hq] using h₀.2
  obtain ⟨hw', hv'⟩ := diam_corners ho.pos h₀.1 h₁ ((g.dist_eq w v).trans hm)
  rcases chord_placement ho.pos g hw hv hne hw' hv' with ⟨_, hs⟩ | ⟨_, hs⟩
  · apply g.injective.mem_set_image.mp
    rw [hs, ← hq]
    exact h.2
  · apply ((chordTurn w v).trans g).injective.mem_set_image.mp
    rw [hs]
    simpa using h.1

private theorem no_patch_pair (hn : 3 ≤ n) (ho : Odd n) (hf : G.Finite)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hm : dist w v = Metric.diam (frame n 1))
    (hc : frame n 1 ⊆ patch n q G ∪ patch n p G)
    (hwq : w ∈ patch n q G) (hvq : v ∈ patch n q G) : False := by
  have hq := patch_midpoint ho.pos hwq hvq hm
  have hp : w ∈ patch n p G := by
    by_contra h
    apply no_patch_near hn ho hf hw hv hm hq
    exact ((patch_closed ho.pos p hf).isOpen_compl.eventually_mem h).mono
      fun _ he hz => (hc hz).resolve_right he
  have hp' : v ∈ patch n p G := by
    by_contra h
    apply no_patch_near hn ho hf hv hw ((dist_comm v w).trans hm) (hq.trans (add_comm _ _))
    exact ((patch_closed ho.pos p hf).isOpen_compl.eventually_mem h).mono
      fun _ he hz => (hc hz).resolve_right he
  have hpq : p = q := by
    have := (patch_midpoint ho.pos hp hp' hm).trans hq.symm
    linear_combination this / 2
  rw [hpq, union_self] at hc
  exact no_patch_near hn ho hf hw hv hm hq (Eventually.of_forall fun _ => @hc _)

/-- The general two-centre obstruction for any finite list of admissible
isometries. Neither a disjointness assumption nor a regularity hypothesis on
the sets originally being moved is used. -/
theorem two_patch_impossible (hn : 3 ≤ n) (ho : Odd n) (hf : G.Finite) (q p : ℂ) :
    ¬ frame n 1 ⊆ patch n q G ∪ patch n p G := by
  intro hc
  obtain ⟨_, hw, _, hv, hm, hpair | hpair⟩ := diameter_pair ho hc
  · exact no_patch_pair hn ho hf hw hv hm hc hpair.1 hpair.2
  · rw [union_comm] at hc
    exact no_patch_pair hn ho hf hw hv hm hc hpair.1 hpair.2

end Poly.TwoCenters
