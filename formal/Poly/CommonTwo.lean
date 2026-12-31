module

public import Poly.CommonTwoDisk

@[expose] public section

/-! The two non-covering theorems of pent6/矩形三份.md. The coverings in
this file may overlap and the prototypes may be arbitrary sets. -/

noncomputable section
namespace Poly.TwoCenters
open Set Hepta Complex
open scoped ComplexConjugate
variable {n : ℕ} {Q U V : Set ℂ} {x q : ℂ} {G : Set Iso}

/-- The members of a group share a prototype and a common image point.
Two of them differ by a half-turn about this image. -/
def Paired (U : Set ℂ) : Prop :=
  ∃ (Q : Set ℂ) (G : Set Iso) (x q : ℂ), G.Finite ∧ U = ⋃ g ∈ G, g '' Q ∧
    (∀ g ∈ G, g x = q) ∧ ∃ f ∈ G, ∃ h ∈ G, ∀ z, h z = q + q - f z

theorem map_turn (g : Iso) (x z : ℂ) : g (x + x - z) = g x + g x - g z := by
  obtain ⟨u, b, he⟩ := iso_form g
  rw [he (x + x - z), he x, he z]
  cases b <;> simp <;> ring

theorem admissible_of_pair {f h : Iso} (hf : f '' Q ⊆ frame n 1)
    (hh : h '' Q ⊆ frame n 1) (ht : ∀ z, h z = f x + f x - f z)
    (g : Iso) : g '' Q ⊆ admissible n (g x) (g.symm.trans f) := by
  rintro _ ⟨z, hz, rfl⟩
  constructor
  · rw [IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]
    exact hf (mem_image_of_mem f hz)
  · rw [← map_turn, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply, map_turn, ← ht]
    exact hh (mem_image_of_mem h hz)

private theorem patch_mono {H : Set Iso} (h : G ⊆ H) : patch n q G ⊆ patch n q H := by
  intro z hz
  obtain ⟨g, hg, ht⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨g, h hg, ht⟩

theorem Paired.subset_patch (ha : Paired U) (hs : U ⊆ frame n 1) :
    ∃ q G, G.Finite ∧ U ⊆ patch n q G := by
  obtain ⟨Q, G, x, q, hfin, rfl, he, f, hf, h, hh, ht⟩ := ha
  have sub (g) (hg : g ∈ G) : g '' Q ⊆ frame n 1 :=
    (subset_iUnion₂_of_subset g hg (Subset.refl _)).trans hs
  rw [← he f hf] at ht
  refine ⟨q, _, hfin.image (fun g => g.symm.trans f), ?_⟩
  intro z hz
  obtain ⟨g, hg, hz⟩ := mem_iUnion₂.mp hz
  refine mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ hg, ?_⟩
  rw [← he g hg]
  exact admissible_of_pair (sub _ hf) (sub _ hh) ht g hz

/-- Two groups, each containing an opposite pair, cannot cover an odd
regular polygon. They may have unrelated prototypes and different sizes. -/
theorem no_two_groups (hn : 3 ≤ n) (ho : Odd n) (hu : Paired U) (hv : Paired V) :
    U ∪ V ≠ frame n 1 := by
  intro hc
  obtain ⟨q, G, hf, hq⟩ := hu.subset_patch (subset_union_left.trans hc.subset)
  obtain ⟨p, H, hf', hp⟩ := hv.subset_patch (subset_union_right.trans hc.subset)
  exact two_patch_impossible hn ho (hf.union hf') q p (hc.symm.subset.trans
    (union_subset_union (hq.trans (patch_mono subset_union_left))
      (hp.trans (patch_mono subset_union_right))))

/-- With one common prototype a single pair of opposite placements already
forces the input point x to have at least three images. -/
theorem three_images (hn : 3 ≤ n) (ho : Odd n) (hfin : G.Finite)
    (hc : (⋃ g ∈ G, g '' Q) = frame n 1) {f h : Iso} (hf : f ∈ G) (hh : h ∈ G)
    (ht : ∀ z, h z = f x + f x - f z) (a b : ℂ) :
    ∃ g ∈ G, g x ≠ a ∧ g x ≠ b := by
  have sub (g) (hg : g ∈ G) : g '' Q ⊆ frame n 1 :=
    (subset_iUnion₂_of_subset g hg (Subset.refl _)).trans hc.subset
  by_contra! hno
  let G' := (fun g : Iso => g.symm.trans f) '' G
  apply two_patch_impossible hn ho (show G'.Finite from hfin.image _) a b
  intro z hz
  rw [← hc] at hz
  obtain ⟨g, hg, hz⟩ := mem_iUnion₂.mp hz
  have hmem : z ∈ patch n (g x) G' := mem_iUnion₂.mpr
    ⟨_, mem_image_of_mem _ hg, admissible_of_pair (sub _ hf) (sub _ hh) ht g hz⟩
  by_cases ha : g x = a
  · exact Or.inl (ha ▸ hmem)
  · exact Or.inr (hno g hg ha ▸ hmem)

/-- The six-placement model with a half-turn, one further isometry, and
three reflected copies. Even an arbitrary involutive isometry C works here. -/
theorem mirror_six (hn : 3 ≤ n) (ho : Odd n) (q : ℂ) (g C : Iso)
    (hC : Function.Involutive C)
    (hc : let W := Q ∪ chordTurn q q '' Q ∪ g '' Q
          W ∪ C '' W = frame n 1) :
    g q ≠ q ∧ g q ≠ C q ∧ (C q ≠ q ∨ C (g q) ≠ g q) := by
  let E := IsometryEquiv.refl ℂ
  let J := chordTurn q q
  let G : Set Iso := {E, J, g, C, J.trans C, g.trans C}
  have hfin : G.Finite := by simp [G]
  have cover : (⋃ h ∈ G, h '' Q) = frame n 1 := by
    dsimp only at hc
    rw [← hc]
    have he : E '' Q = Q := image_id' _
    have hf (f : Iso) : f.trans C '' Q = C '' (f '' Q) := (image_image C f Q).symm
    simp [G, he, hf, J, image_union, union_assoc, union_comm, union_left_comm]
  have hE : E ∈ G := by simp [G]
  have hJ : J ∈ G := by simp [G]
  have ht (z : ℂ) : J z = E q + E q - E z := rfl
  have left := three_images hn ho hfin cover hE hJ ht q (C q)
  have right := three_images hn ho hfin cover hE hJ ht q (g q)
  have key (h : Iso) (hh : h ∈ G) : h q = q ∨ h q = C q ∨ h q = g q ∨ h q = C (g q) := by
    simp only [G, mem_insert_iff, mem_singleton_iff] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | simp [J]
  obtain ⟨f, hf, h₀, h₁⟩ := left
  obtain ⟨l, hl, h₂, h₃⟩ := right
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h := key f hf
    simp [he, h₀, h₁] at h
  · intro he
    have h := key f hf
    simp [he, hC q, h₀, h₁] at h
  · by_contra! h
    have hh := key l hl
    simp [h.1, h.2, h₂, h₃] at hh

end Poly.TwoCenters

namespace Poly.Dissection
open Set Hepta
variable {n k : ℕ}

/-- In a dissection, the midpoint of a relative half-turn must have a
preimage that is sent by all the placements to at least three points. -/
theorem three_images_of_halfturn (D : Dissection n k) (hn : 3 ≤ n) (ho : Odd n)
    {i j : Fin k} {q : ℂ} (ht : D.rel i j = chordTurn q q) (a b : ℂ) :
    ∃ l, D.rel i l q ≠ a ∧ D.rel i l q ≠ b := by
  have hc : (⋃ g ∈ range D.f, g '' D.P) = frame n 1 := by rw [biUnion_range, D.cover]
  have he (z : ℂ) : D.f j z = D.f i ((D.f i).symm q) + D.f i ((D.f i).symm q) - D.f i z := by
    rw [IsometryEquiv.apply_symm_apply]
    simpa [rel] using congrArg (fun g : Iso => g (D.f i z)) ht
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := TwoCenters.three_images hn ho (finite_range D.f) hc
    (mem_range_self i) (mem_range_self j) he a b
  exact ⟨l, hl⟩

end Poly.Dissection
