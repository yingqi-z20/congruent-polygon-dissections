module

public import Poly.DiameterMotion

@[expose] public section

/-! Vertex contact and non-symmetric motions fixing the centre.
For odd side count the longest chords give a closed odd walk. This suffices
for the obstruction, even without proving that the walk is simple. -/

noncomputable section
namespace Poly.Dissection
open Hepta Set

variable {n k : ℕ} (D : Dissection n k)

/-- The indices of all pieces containing at least one vertex. -/
def cornerParts : Set (Fin k) := {i | ∃ x ∈ crown n 1, x ∈ D.part i}

/-- A single piece missing every vertex forces strict diameter loss in all pieces. -/
theorem short_of_no_corner (hn : 0 < n) {i : Fin k} (hi : i ∉ D.cornerParts) :
    Metric.diam D.P < Metric.diam (frame n 1) := by
  obtain ⟨x, hx, y, hy, hd⟩ := D.part_diam_pair hn i
  rw [← hd]
  refine lt_of_le_of_ne (Metric.dist_le_diam_of_mem (frame_bounded hn) (D.sub i hx) (D.sub i hy)) ?_
  exact fun e => hi ⟨x, (diam_corners hn (D.sub i hx) (D.sub i hy) e).1, hx⟩

/-- A proper colouring of a closed odd walk requires at least three colours. -/
private theorem three_colours {α : Type*} [Finite α] (s : Set α)
    (hn : Odd n) (c : ℕ → α) (hc : ∀ i, c i ∈ s) (hd : ∀ i, c i ≠ c (i + 1))
    (he : c n = c 0) : 3 ≤ s.ncard := by
  by_contra! hlt
  have htwo (i : ℕ) : c (i + 2) = c i := by
    by_contra hne
    have h₃ : ({c i, c (i+1), c (i+2)} : Set α).ncard = 3 :=
      ncard_eq_three.mpr ⟨_, _, _, hd i, Ne.symm hne, hd (i + 1), rfl⟩
    have hs : ({c i, c (i+1), c (i+2)} : Set α) ⊆ s := by
      simp only [insert_subset_iff, singleton_subset_iff, hc, and_self]
    exact hlt.not_ge (h₃ ▸ ncard_le_ncard hs)
  have hor (m : ℕ) : c (2 * m + 1) = c 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, htwo, ih]
  obtain ⟨m, rfl⟩ := hn
  exact hd 0 (he.symm.trans (hor m))

/-- At least three pieces of any dissection with at least three parts of an
odd-sided regular polygon meet a vertex. No restriction on orientations. -/
theorem three_corner_parts (hn : Odd n) (hk : 3 ≤ k) : 3 ≤ D.cornerParts.ncard := by
  have hn' : 0 < n := hn.pos
  by_contra! hlt
  have hsmall : D.cornerParts.ncard < (univ : Set (Fin k)).ncard := by
    rw [ncard_univ, Nat.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_ncard_lt_ncard hsmall
  have hs := D.short_of_no_corner hn' hi
  let w := root n ^ (n / 2)
  have hw : w ^ n = 1 := root_pow_n hn' _
  have hv (m : ℕ) : w ^ m ∈ crown n 1 := by
    change (w ^ m) ^ n = 1 ^ n
    rw [← pow_mul, mul_comm, pow_mul, hw, one_pow, one_pow]
  choose owner ho using fun p : ↥(crown n 1) =>
    D.covered (subset_convexHull ℝ (crown n 1) p.property)
  let c (m : ℕ) := owner ⟨w ^ m, hv m⟩
  have hc (m : ℕ) : w ^ m ∈ D.part (c m) := ho ⟨_, hv m⟩
  have hne (m : ℕ) : c m ≠ c (m + 1) := by
    intro e
    have hx := hc (m + 1)
    rw [← e, pow_succ] at hx
    have hd := Metric.dist_le_diam_of_mem (D.part_compact hn' _).isBounded (hc m) hx
    rw [far_corner_dist hn' (hv m), D.diam_part] at hd
    exact hs.not_ge hd
  have he : c n = c 0 := congrArg owner (Subtype.ext (hw.trans (pow_zero w).symm))
  exact hlt.not_ge (three_colours _ hn c (fun m => ⟨_, hv m, hc m⟩) hne he)

private theorem symm_image {S T : Set ℂ} {g : Iso} (he : g '' S = T) : g.symm '' T = S := by
  rw [← he, g.image_symm, preimage_image_eq _ g.injective]

/-- A centred isometry carrying a touching piece to any piece is a symmetry
of the whole polygon. In particular the target piece touches a vertex too. -/
theorem centred_of_contact (hn : 0 < n) {i j : Fin k} (hi : i ∈ D.cornerParts)
    {g : Iso} (h₀ : g 0 = 0) (he : g '' D.part i = D.part j) :
    g '' frame n 1 = frame n 1 ∧ j ∈ D.cornerParts := by
  obtain ⟨x, hx, hxi⟩ := hi
  have hy : g x ∈ D.part j := he ▸ mem_image_of_mem g hxi
  have huv : g x ∈ crown n 1 := by
    apply unit_crown hn (D.sub j hy)
    rw [← dist_zero_right, ← h₀, g.dist_eq, dist_zero_right]
    exact crown_unit hn norm_one hx
  exact ⟨crown_motion hn g h₀ hx huv, _, huv, hy⟩

/-- Both members of a non-symmetric centred pair miss all vertices. -/
theorem centred_pair_misses (hn : 0 < n) {i j : Fin k} {g : Iso}
    (h₀ : g 0 = 0) (he : g '' D.part i = D.part j) (hbad : g '' frame n 1 ≠ frame n 1) :
    i ∉ D.cornerParts ∧ j ∉ D.cornerParts := by
  have hi : i ∉ D.cornerParts := fun h => hbad (D.centred_of_contact hn h h₀ he).1
  refine ⟨hi, fun hj => hi (D.centred_of_contact hn hj ?_ (symm_image he)).2⟩
  exact g.symm_apply_eq.mpr h₀.symm

/-- At least three indices have no non-symmetric centred mate, even if a
mate may be witnessed by any isometry, independently of the given placements. -/
theorem three_without_centred_mate (hn : Odd n) (hk : 3 ≤ k) :
    3 ≤ {i : Fin k | ∀ (j : Fin k) (g : Iso), g 0 = 0 → g '' D.part i = D.part j →
      g '' frame n 1 = frame n 1}.ncard := by
  refine (D.three_corner_parts hn hk).trans (ncard_le_ncard ?_)
  exact fun _ hi _ _ h₀ he => (D.centred_of_contact hn.pos hi h₀ he).1

/-- In a six-piece dissection with two distinct pairs of centred images
(e.g. left multiplication by the same reflection of the polygon), a centred
relative placement between those pairs is a symmetry of the polygon. -/
theorem paired_six_central (E : Dissection n 6) (hn : Odd n)
    {i j i' j' : Fin 6} (hd : ({i, j, i', j'} : Set (Fin 6)).ncard = 4)
    {C : Iso} (hC : C 0 = 0)
    (hi : C '' E.part i = E.part i') (hj : C '' E.part j = E.part j')
    (h₀ : E.rel i j 0 = 0) : E.rel i j '' frame n 1 = frame n 1 := by
  by_contra hbad
  obtain ⟨hni, hnj⟩ := E.centred_pair_misses hn.pos h₀ (E.rel_part i j) hbad
  have hC' : C.symm 0 = 0 := C.symm_apply_eq.mpr hC.symm
  have hni' : i' ∉ E.cornerParts :=
    fun h => hni (E.centred_of_contact hn.pos h hC' (symm_image hi)).2
  have hnj' : j' ∉ E.cornerParts :=
    fun h => hnj (E.centred_of_contact hn.pos h hC' (symm_image hj)).2
  have hs : ({i, j, i', j'} : Set (Fin 6)) ⊆ E.cornerPartsᶜ := by
    simp [insert_subset_iff, hni, hnj, hni', hnj']
  have h := ncard_le_ncard hs
  rw [hd, ncard_compl, Nat.card_fin] at h
  have := E.three_corner_parts hn (by decide)
  omega

end Poly.Dissection
