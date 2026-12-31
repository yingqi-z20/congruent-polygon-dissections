module

public import Poly.CommonAxis

@[expose] public section

/-! A common image point forces the existence of a common preimage of the
centre. No assumption is made on the location of either point in its tile. -/

noncomputable section
namespace Poly.Dissection
open Set Hepta Complex Filter Common
open scoped ComplexConjugate Topology
variable {n k : ℕ} (D : Dissection n k) {x d a : ℂ} {o : Fin k}

theorem rel_fixes (h : ∀ i, D.f i x = d) (i j : Fin k) : D.rel i j d = d := by
  rw [← h i, rel, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply, h j, h i]

theorem rel_mem (i j : Fin k) {z : ℂ} (hz : z ∈ D.part i) : D.rel i j z ∈ D.part j := by
  rw [← D.rel_part i j]
  exact mem_image_of_mem _ hz

theorem rel_injective (i : Fin k) : Function.Injective (D.rel i) := by
  intro j l he
  by_contra hne
  have hp : D.part j = D.part l := by rw [← D.rel_part i j, he, D.rel_part]
  obtain ⟨z, hz⟩ := D.part_thick j
  exact disjoint_left.mp (D.apart hne) hz (show z ∈ interior (D.part l) from hp ▸ hz)

theorem rel_ne_refl {i j : Fin k} (hne : i ≠ j) : D.rel i j ≠ IsometryEquiv.refl ℂ := by
  intro he
  exact hne ((D.rel_injective i) (show D.rel i i = D.rel i j by
    rw [he]
    exact IsometryEquiv.ext fun z => (D.f i).apply_symm_apply z))

/-- Near a fixed point all pieces that can occur must contain the point. -/
theorem near_parts (a : ℂ) :
    ∀ᶠ z in 𝓝 a, ∀ i, z ∈ D.part i → a ∈ D.part i := by
  apply eventually_all.mpr
  intro i
  by_cases h : a ∈ D.part i
  · exact Eventually.of_forall (fun _ _ => h)
  · exact ((D.region i).closed.isOpen_compl.eventually_mem h).mono fun _ hn hz => (hn hz).elim

/-- The portion Q containing the farthest vertex a may have a reflected copy
inside the frame. If the reflection fixes a and d, it fixes the centre too.
In the two-vertex case the nonidentity reflection is ruled out altogether. -/
private theorem local_fixed (hn : 3 ≤ n) (hd : d ≠ 0) (h : ∀ i, D.f i x = d)
    (ha : Far n d a) (ho : a ∈ D.part o) (g : Iso) (hg : g d = d) (hga : g a = a)
    (hq : ∀ z ∈ D.part o, g z ∈ frame n 1) : g 0 = 0 := by
  have hn' : 0 < n := by omega
  by_cases hre : g = IsometryEquiv.refl ℂ
  · rw [hre]; rfl
  -- No second farthest vertex can belong to Q.
  have uniq (b : ℂ) (hb : Far n d b) (hm : b ∈ D.part o) : b = a := by
    by_contra hne
    apply hre
    apply ha.tangent hb hn hd hne hg hga zero_lt_one
    simpa using hq b hm
  -- Each piece meeting a must be either Q or g(Q).
  have hit (j : Fin k) (hj : a ∈ D.part j) : D.rel o j a = a := by
    have ht := D.rel_mem j o hj
    have hb := ha.transport hn' _ (D.rel_fixes h j o) (D.sub o ht)
    have he := uniq _ hb ht
    calc
      D.rel o j a = D.rel o j (D.rel j o a) := congrArg _ he.symm
      _ = a := by simp [rel]
  have inside (j : Fin k) (hj : a ∈ D.part j) (z : ℂ) (hz : z ∈ D.part j) :
      g z ∈ frame n 1 := by
    rw [← D.rel_part o j] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases fixed_pair_unique (ha.ne hn) hg hga hre (D.rel o j) (D.rel_fixes h o j)
        (hit j hj) with he | he
    · rw [he]
      exact hq y hy
    · rw [he, fixed_pair_twice (ha.ne hn) hg hga]
      exact D.sub o hy
  -- Thus g preserves the frame locally at a. The tangent test excludes
  -- every second farthest vertex, even if absent from Q.
  have unique (b : ℂ) (hb : Far n d b) : b = a := by
    by_contra hne
    have near := (tend_line a (b - a)).eventually (D.near_parts a)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨t, ht, ht', hnear⟩ := (eventually_mem_nhdsWithin.and (hsmall.and near)).exists
    have hmem : a + t • (b - a) ∈ frame n 1 := by
      apply (convex_convexHull ℝ _).segment_subset ha.mem hb.mem
      rw [segment_eq_image']
      exact ⟨t, ⟨le_of_lt ht, ht'.le⟩, rfl⟩
    obtain ⟨j, hj⟩ := D.covered hmem
    exact hre (ha.tangent hb hn hd hne hg hga ht (inside j (hnear j hj) _ hj))
  -- All placements now fix the unique farthest vertex. The reflection
  -- preserves their union, so it fixes the centre of the polygon.
  have all (z : ℂ) (hz : z ∈ frame n 1) : g z ∈ frame n 1 := by
    obtain ⟨j, hj⟩ := D.covered hz
    have ha' := D.rel_mem o j ho
    have he := unique _ (ha.transport hn' _ (D.rel_fixes h o j) (D.sub j ha'))
    exact inside j (he ▸ ha') z hj
  apply center_fixed hn g
  exact Subset.antisymm (image_subset_iff.mpr all) fun z hz =>
    ⟨g z, all z hz, fixed_pair_twice (ha.ne hn) hg hga z⟩

/-- Even an off-centre common image implies a common preimage of the centre.
The proof takes one piece containing a farthest vertex as the new prototype. -/
theorem common_origin (hn : 3 ≤ n) (h : ∀ i, D.f i x = d) :
    ∃ y, ∀ i, D.f i y = 0 := by
  by_cases hd : d = 0
  · exact ⟨x, fun i => (h i).trans hd⟩
  have hn' : 0 < n := by omega
  obtain ⟨a, ha⟩ := exists_far hn' d
  obtain ⟨o, ho⟩ := D.covered ha.mem
  refine ⟨(D.f o).symm 0, fun i => ?_⟩
  change D.rel o i 0 = 0
  have hf := D.rel_fixes h o i
  have hq (z) (hz : z ∈ D.part o) := D.sub i (D.rel_mem o i hz)
  have hb := ha.transport hn' _ hf (hq a ho)
  rcases ha.eq_or_axis hb hn' hd with he | he
  · exact D.local_fixed hn hd h ha ho _ hf he hq
  -- Compose with the mother reflection swapping the two farthest vertices.
  have haxis : axis d hd '' frame n 1 = frame n 1 :=
    crown_motion hn' _ (axis_zero hd) ha.vertex (he ▸ hb.vertex)
  have hzero := D.local_fixed hn hd h ha ho ((D.rel o i).trans (axis d hd))
    (by rw [IsometryEquiv.trans_apply, hf, axis_self])
    (by rw [IsometryEquiv.trans_apply, he, axis_twice])
    (fun z hz => image_subset_iff.mp haxis.subset (hq z hz))
  exact (axis d hd).injective (hzero.trans (axis_zero hd).symm)

end Poly.Dissection
