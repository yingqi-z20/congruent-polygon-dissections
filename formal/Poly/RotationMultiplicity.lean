module

public import Poly.RotationHull

@[expose] public section

/-! Uniform corner multiplicity without angle measure. If one outer
corner is singly occupied, the corresponding copy fills its hull locally.
Transport this property to every hull vertex of every copy. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex OrbitGroups Filter
open scoped Topology

variable {n k : ℕ} {P : Set ℂ} {D : Dissection n k} {c u v z : ℂ} {w : ℝ}

theorem AtCorner.vertex_dist (H : AtCorner n P c v w)
    (hn : 0 < n) (hv : v ∈ crown n 1) : dist v c = w := by
  rw [dist_eq_norm,H.center,show v-(1-(w:ℂ))*v = w*v by ring,norm_mul,crown_unit hn norm_one hv,
    mul_one,Complex.norm_real,Real.norm_of_nonneg H.pos.le]

theorem AtCorner.normalize (H : AtCorner n P c v w)
    (hn : 0 < n) (hz : z ∈ convexHull ℝ P) (hd : dist z c = w) :
    (z-c)/(w:ℂ) ∈ crown n 1 := by
  have hw := ofReal_ne_zero.mpr H.pos.ne'
  apply unit_crown hn
  · rw [H.hull,← scale_frame _ hw] at hz
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hz
    change (c + (w:ℂ)*x-c)/(w:ℂ) ∈ _
    rwa [add_sub_cancel_left,mul_div_cancel_left₀ _ hw]
  rw [norm_div,← dist_eq_norm,hd,Complex.norm_real,Real.norm_of_nonneg H.pos.le,
    div_self H.pos.ne']

/-- The rotation subgroup acts transitively on the extremal points of
a copy based at an outer vertex. -/
theorem AtCorner.align (H : AtCorner n P c v w) (h : Symmetric n c P)
    (hn : 0 < n) (hv : v ∈ crown n 1) (hz : z ∈ convexHull ℝ P) (hd : dist z c = w) :
    ∃ g : Iso, g '' P = P ∧ g z = v := by
  have hw := ofReal_ne_zero.mpr H.pos.ne'
  let q := (z-c)/(w:ℂ)
  have hq : q ∈ crown n 1 := H.normalize hn hz hd
  have hq' := crown_ne hq hn one_ne_zero
  have hr := crown_div one_ne_zero hv hq
  let r : Circle := ⟨v/q,by
    change v/q ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact crown_unit hn norm_one hr⟩
  let g := (IsometryEquiv.subRight c).trans ((rotation r).toIsometryEquiv.trans
    (IsometryEquiv.addLeft c))
  refine ⟨g,h.turn hn hr,?_⟩
  change c + v/q*(z-c) = v
  have he : z-c = w*q := (mul_div_cancel₀ _ hw).symm
  rw [he,show v/q*((w:ℂ)*q) = w*v by field_simp,H.center]
  ring

/-- A singly occupied outer vertex. -/
def Single (D : Dissection n k) (v : ℂ) : Prop := ∃! i, v ∈ D.part i

/-- Two distinct copies occupy the vertex, and no others do. -/
def Double (D : Dissection n k) (v : ℂ) : Prop :=
  ∃ i j, i ≠ j ∧ v ∈ D.part i ∧ v ∈ D.part j ∧ ∀ l, v ∈ D.part l → l = i ∨ l = j

namespace Configuration

theorem align (H : Configuration D c w) (hv : v ∈ crown n 1)
    {i : Fin k} (hi : v ∈ D.part i) {j : Fin k}
    (hz : z ∈ convexHull ℝ (D.part j)) (hd : dist z (D.f j c) = w) :
    ∃ g : Iso, g '' D.part j = D.part i ∧ g z = v := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.sides
  have hz' := mem_image_of_mem (D.rel j i) hz
  rw [iso_hull,D.rel_part] at hz'
  have hd' : dist (D.rel j i z) (D.f i c) = w := by
    rw [← show D.rel j i (D.f j c) = D.f i c by simp [Dissection.rel],
      IsometryEquiv.dist_eq,hd]
  obtain ⟨f,hf,he⟩ := (H.corner hv hi).align (H.part i) hn hv hz' hd'
  exact ⟨(D.rel j i).trans f,(image_image f (D.rel j i) _).symm.trans (by rw [D.rel_part,hf]),he⟩

/-- A single corner forces local filling at *all* hull vertices, including
those of pieces which do not meet the outer vertices at all. -/
theorem filled (H : Configuration D c w) (hv : v ∈ crown n 1) (hs : Single D v)
    {j : Fin k} (hz : z ∈ convexHull ℝ (D.part j)) (hd : dist z (D.f j c) = w) :
    ∀ᶠ x in 𝓝 z, x ∈ convexHull ℝ (D.part j) → x ∈ D.part j := by
  obtain ⟨i,hi,hu⟩ := hs
  obtain ⟨g,hg,rfl⟩ := H.align hv hi hz hd
  filter_upwards [(g.continuous.tendsto z).eventually (D.near_parts (g z))] with x hx
  intro hm
  have hgx := mem_image_of_mem g hm
  rw [iso_hull,hg] at hgx
  obtain ⟨l,hl⟩ := D.covered (convexHull_min (D.sub i) (convex_convexHull ℝ _) hgx)
  rw [hu l (hx l hl),← hg] at hl
  obtain ⟨y,hy,he⟩ := hl
  exact g.injective he ▸ hy

theorem single_all (H : Configuration D c w) (hv : v ∈ crown n 1) (hs : Single D v)
    (hu : u ∈ crown n 1) : Single D u := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.sides
  obtain ⟨i,hi⟩ := D.covered (subset_convexHull ℝ _ hu)
  refine ⟨i,hi,?_⟩
  intro j hj
  have hfill := H.filled hv hs (subset_convexHull ℝ _ hi) ((H.corner hu hi).vertex_dist hn hu)
  have hclose : u ∈ closure (interior (D.part j)) := by rwa [part_regular]
  obtain ⟨x,hx,hf⟩ := ((mem_closure_iff_frequently.mp hclose).and_eventually hfill).exists
  apply part_unique hx
  apply hf
  rw [H.same_hull hu hi hj]
  exact subset_convexHull ℝ _ (interior_subset hx)

theorem multiplicity (H : Configuration D c w) :
    (∀ v ∈ crown n 1, Single D v) ∨ (∀ v ∈ crown n 1, Double D v) := by
  by_cases hs : ∃ v ∈ crown n 1, Single D v
  · obtain ⟨v,hv,hs⟩ := hs
    exact .inl (fun _ hu => H.single_all hv hs hu)
  right
  intro v hv
  obtain ⟨i,hi⟩ := D.covered (subset_convexHull ℝ _ hv)
  have hex : ∃ j, v ∈ D.part j ∧ j ≠ i := by
    by_contra! he
    exact hs ⟨v,hv,i,hi,he⟩
  obtain ⟨j,hj,hne⟩ := hex
  refine ⟨i,j,hne.symm,hi,hj,?_⟩
  intro l hl
  exact or_iff_not_imp_left.mpr (fun h => H.at_most_two hv hi hl hj (Ne.symm h) hne.symm)

theorem double_bound (H : Configuration D c w) (hk : 3 ≤ k)
    (hs : ∀ v ∈ crown n 1, Double D v) : 2*n ≤ k := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) H.sides
  let _ : NeZero n := ⟨hn.ne'⟩
  choose i j h using (fun a : Fin n => hs _ (sec_vertex hn a.val))
  let f (p : Bool × Fin n) := if p.1 then i p.2 else j p.2
  have hf (p : Bool × Fin n) : root n ^ p.2.val ∈ D.part (f p) := by
    dsimp only [f]
    split
    · exact (h _).2.1
    exact (h _).2.2.1
  have hinj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have hx := hf (a,x)
    rw [he] at hx
    have hxy : x = y := Fin.ext ((root_primitive hn).pow_inj x.isLt y.isLt
      (H.only_vertex (H.lt_one hk) (sec_vertex hn _) (sec_vertex hn _) hx (hf _)))
    subst y
    cases a <;> cases b <;> simp [f,(h x).1,(h x).1.symm] at he ⊢
  simpa using Fintype.card_le_of_injective f hinj

end Configuration
end Poly.Rotation
