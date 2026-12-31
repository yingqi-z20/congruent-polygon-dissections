module

public import Poly.RotationMirror

@[expose] public section

/-! Consequences of a full cyclic symmetry. The pieces share a regular
hull shape. Except for dissections into one or two pieces the scale is
strictly smaller than the outer scale, and a single copy meets at most
one outer vertex. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex OrbitGroups

variable {n k : ℕ} {D : Dissection n k} {c v : ℂ} {w : ℝ}

structure Configuration (D : Dissection n k) (c : ℂ) (w : ℝ) : Prop where
  sides : 3 ≤ n
  symmetric : Symmetric n c D.P
  pos : 0 < w
  le_one : w ≤ 1
  radius : ∀ i, Radius (D.part i) (D.f i c) w
  hull : ∀ i, ∃ g : Iso, g 0 = D.f i c ∧ convexHull ℝ (D.part i) = g '' frame n w
  corner : ∀ {v}, v ∈ crown n 1 → ∀ {i}, v ∈ D.part i → AtCorner n (D.part i) (D.f i c) v w

/-- There is a common scale for all pieces, regardless of orientation. -/
theorem configuration (D : Dissection n k) (hn : 3 ≤ n) (h : Symmetric n c D.P) :
    ∃ w, Configuration D c w := by
  have hv : (1:ℂ) ∈ crown n 1 := rfl
  obtain ⟨o,ho⟩ := D.covered (subset_convexHull ℝ _ hv)
  obtain ⟨w,hw⟩ := (h.part (D := D) o).corner hn (D.part_thick o) (D.sub o) hv ho
  have hrel (i) : D.rel o i (D.f o c) = D.f i c := by simp [Dissection.rel]
  have hr (i) : Radius (D.part i) (D.f i c) w := by
    simpa only [hrel,D.rel_part] using hw.radius.image (D.rel o i)
  refine ⟨w,hn,h,hw.pos,hw.le_one,hr,?_,?_⟩
  · intro i
    let g := (IsometryEquiv.addLeft (D.f o c)).trans (D.rel o i)
    refine ⟨g,?_,?_⟩
    · change D.rel o i (D.f o c + 0) = _
      rw [add_zero,hrel]
    change _ = (fun z => D.rel o i (IsometryEquiv.addLeft (D.f o c) z)) '' _
    rw [← image_image,← hw.hull,iso_hull,D.rel_part]
  · intro v hv i hi
    obtain ⟨u,hu⟩ := (h.part (D := D) i).corner hn (D.part_thick i) (D.sub i) hv hi
    rwa [← hu.radius.unique (hr i)]

namespace Configuration

theorem part (H : Configuration D c w) (i : Fin k) :
    Symmetric n (D.f i c) (D.part i) := H.symmetric.part (D := D) _

theorem same_hull (H : Configuration D c w) (hv : v ∈ crown n 1)
    {i j : Fin k} (hi : v ∈ D.part i) (hj : v ∈ D.part j) :
    convexHull ℝ (D.part i) = convexHull ℝ (D.part j) := by
  rw [(H.corner hv hi).hull,(H.corner hv hj).hull,(H.corner hv hi).center,(H.corner hv hj).center]

theorem two_at_vertex (H : Configuration D c w) (hv : v ∈ crown n 1)
    {i j : Fin k} (hi : v ∈ D.part i) (hj : v ∈ D.part j) (hne : i ≠ j) :
    D.part j = mirror (D.f i c) '' D.part i := by
  have hs : D.rel i j '' D.part i ⊆ convexHull ℝ (D.part i) := by
    rw [D.rel_part,H.same_hull hv hi hj]
    exact subset_convexHull _ _
  have he := (H.part i).two_images H.sides H.pos (H.corner hv hi).hull _ hs
  rw [D.rel_part] at he
  exact he.resolve_left (fun h => hne (part_injective D h.symm))

theorem at_most_two (H : Configuration D c w) (hv : v ∈ crown n 1)
    {i j l : Fin k} (hi : v ∈ D.part i) (hj : v ∈ D.part j) (hl : v ∈ D.part l)
    (hne : i ≠ j) (hne' : i ≠ l) : j = l :=
  part_injective D ((H.two_at_vertex hv hi hj hne).trans (H.two_at_vertex hv hi hl hne').symm)

theorem unit_le_two (H : Configuration D c w) (hw : w = 1) : k ≤ 2 := by
  have hv : (1:ℂ) ∈ crown n 1 := rfl
  obtain ⟨i,hi⟩ := D.covered (subset_convexHull ℝ _ hv)
  have hcorner := H.corner hv hi
  have hull : convexHull ℝ (D.part i) = frame n 1 := by
    rw [hcorner.hull,hcorner.center,hw,ofReal_one,sub_self,zero_mul]
    exact (congrArg (fun f : ℂ → ℂ => f '' frame n 1) (show ⇑(IsometryEquiv.addLeft (0:ℂ)) = id
      from funext zero_add)).trans (image_id _)
  have hinj : Function.Injective fun j => D.rel i j '' D.part i := by
    simpa only [D.rel_part] using part_injective D
  have hs (j) : D.rel i j '' D.part i ⊆ convexHull ℝ (D.part i) := by
    rw [D.rel_part,hull]
    exact D.sub _
  simpa using (H.part i).card_le_two H.sides H.pos hcorner.hull (D.rel i) hinj hs

theorem lt_one (H : Configuration D c w) (hk : 3 ≤ k) : w < 1 :=
  H.le_one.lt_of_ne (fun he => by have := H.unit_le_two he; omega)

theorem only_vertex (H : Configuration D c w) (hw : w < 1)
    {u : ℂ} (hv : v ∈ crown n 1) (hu : u ∈ crown n 1) {i : Fin k}
    (hi : v ∈ D.part i) (hj : u ∈ D.part i) : v = u := by
  have hne : 1-(w:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hw.ne')
  exact mul_left_cancel₀ hne ((H.corner hv hi).center.symm.trans (H.corner hu hj).center)

theorem sides_le (H : Configuration D c w) (hk : 3 ≤ k) : n ≤ k := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.sides
  let _ : NeZero n := ⟨hn.ne'⟩
  choose f hf using (fun i : Fin n => D.covered (subset_convexHull ℝ _ (sec_vertex hn i.val)))
  have hinj : Function.Injective f := by
    intro i j he
    have hi := hf i
    rw [he] at hi
    exact Fin.ext ((root_primitive hn).pow_inj i.isLt j.isLt
      (H.only_vertex (H.lt_one hk) (sec_vertex hn _) (sec_vertex hn _) hi (hf j)))
  simpa using Fintype.card_le_of_injective f hinj

end Configuration

/-- A general strictness range that does not require local edge counting. -/
theorem order_lt_of_lt_sides (D : Dissection n k) (hn : 3 ≤ n) (hk : 3 ≤ k)
    (hkn : k < n) {m : ℕ} (h : Symmetric m c D.P) : m < n := by
  refine (order_le D hn h).lt_of_ne ?_
  rintro rfl
  obtain ⟨w,H⟩ := configuration D hn h
  exact hkn.not_ge (H.sides_le hk)

end Poly.Rotation
