module

public import Poly.HexPlane

@[expose] public section

/-!
# Parallelograms and triples in a regular hexagon

The standard parallelogram has adjacent sides of lengths `a,b` meeting
at 60 degrees. Each of the three parts is allowed its own isometry when
forming the prototype. The subsequent dissection moves the prototype only
as a whole.
-/

noncomputable section
namespace Poly.HexPlane
open Set Hepta

def para (a b : ℝ) : Set ℂ := E '' (Icc 0 a ×ˢ Icc 0 b)

theorem para_cell {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Cell (para a b) := by
  constructor
  · let L := E.toLinearEquiv.toLinearMap
    refine ⟨_, (((finite_singleton a).insert 0).prod ((finite_singleton b).insert 0)).image L, ?_⟩
    rw [← L.image_convexHull, convexHull_prod, convexHull_pair, convexHull_pair,
      segment_eq_Icc ha.le, segment_eq_Icc hb.le]
    rfl
  · change (interior (E.toHomeomorph '' _)).Nonempty
    rw [← Homeomorph.image_interior, interior_prod_eq, interior_Icc, interior_Icc]
    exact ((nonempty_Ioo.mpr ha).prod (nonempty_Ioo.mpr hb)).image _

theorem para_connected {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPathConnected (interior (para a b)) :=
  (para_cell ha hb).body.convex.interior.isPathConnected (para_cell ha hb).thick

theorem mem_para (a b : ℝ) (p : ℝ × ℝ) :
    E p ∈ para a b ↔ p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc 0 b := E.injective.mem_set_image

theorem interior_para (a b : ℝ) (p : ℝ × ℝ) :
    E p ∈ interior (para a b) ↔ p.1 ∈ Ioo 0 a ∧ p.2 ∈ Ioo 0 b := by
  change E p ∈ interior (E.toHomeomorph '' (Icc 0 a ×ˢ Icc 0 b)) ↔ _
  rw [← Homeomorph.image_interior, interior_prod_eq, interior_Icc, interior_Icc]
  exact E.injective.mem_set_image

/-- A stronger concrete form of the three-parallelogram requirement. -/
def Triple (P : Set ℂ) : Prop :=
  ∃ (a b : ℝ) (g : Fin 3 → Iso), 0 < a ∧ 0 < b ∧
    Tiling P (fun i => g i '' para a b)

theorem Triple.region {P : Set ℂ} (h : Triple P) : Region P := by
  obtain ⟨a,b,g,ha,hb,h⟩ := h
  rw [← h.cover]
  exact region_iUnion fun i => (region_cell (para_cell ha hb)).image (g i)

/-- The strong form includes path connectedness of the interior. -/
def ThreeDissection (k : ℕ) : Prop :=
  ∃ D : Dissection 6 k, IsPathConnected (interior D.P) ∧ Triple D.P

theorem ThreeDissection.splits {k : ℕ} (h : ThreeDissection k) : Splits 6 k :=
  ⟨h.choose⟩

theorem three_of_tiling {ι : Type*} [Fintype ι] {k : ℕ} {P : Set ℂ}
    (f : ι → Iso) (h : Tiling (frame 6 1) (fun i => f i '' P))
    (hk : Fintype.card ι = k) (hc : IsPathConnected (interior P)) (h₃ : Triple P) :
    ThreeDissection k := by
  let e := (Fintype.equivFinOfCardEq hk).symm
  exact ⟨⟨P, fun i => f (e i), h₃.region, hc.nonempty,
    (h.reindex e).cover, (h.reindex e).apart⟩,hc,h₃⟩

/-- Change the scale of a whole tiling, retaining an explicit prototype. -/
def shrink (s : ℝ) (P : Set ℂ) : Set ℂ := (fun z : ℂ => (s:ℂ)⁻¹ * z) '' P

theorem shrink_tiling {s : ℝ} (hs : 0 < s) {ι : Type*} {T P : Set ℂ}
    {f : ι → Iso} (h : Tiling T (fun i => f i '' P)) :
    ∃ g : ι → Iso, Tiling (shrink s T) (fun i => g i '' shrink s P) := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let u := Homeomorph.mulLeft₀ (s : ℂ) hs'
  refine ⟨fun i => scaledIso hs' (f i), ?_⟩
  have eq (i : ι) : scaledIso hs' (f i) '' shrink s P = u.symm '' (f i '' P) := by
    change scaledIso hs' (f i) '' (u.symm '' P) = _
    rw [image_image,image_image]
    apply image_congr
    intro z _
    change u.symm (f i (u (u.symm z))) = _
    rw [u.apply_symm_apply]
  simp_rw [eq]
  exact h.homeo u.symm

theorem shrink_para {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    shrink s (para a b) = para (a/s) (b/s) := by
  let u := Homeomorph.mulLeft₀ (s : ℂ) (by exact_mod_cast hs.ne')
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  change E (x,y) ∈ u.symm '' para a b ↔ _
  rw [Homeomorph.image_eq_preimage_symm, Homeomorph.symm_symm, mem_preimage]
  change (s:ℂ) * E (x,y) ∈ para a b ↔ _
  rw [← Complex.real_smul, ← map_smul, mem_para, mem_para]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mem_Icc, le_div_iff₀ hs,
    mul_nonneg_iff_of_pos_right hs, mul_comm s]

theorem Triple.shrink {P : Set ℂ} (h : Triple P) {s : ℝ} (hs : 0 < s) :
    Triple (shrink s P) := by
  obtain ⟨a,b,f,ha,hb,ht⟩ := h
  obtain ⟨g,hg⟩ := shrink_tiling hs ht
  rw [shrink_para hs] at hg
  exact ⟨a/s,b/s,g,div_pos ha hs,div_pos hb hs,hg⟩

theorem shrink_connected {P : Set ℂ} (h : IsPathConnected (interior P))
    {s : ℝ} (hs : 0 < s) : IsPathConnected (interior (shrink s P)) := by
  let u := Homeomorph.mulLeft₀ (s : ℂ) (by exact_mod_cast hs.ne')
  change IsPathConnected (interior (u.symm '' P))
  rw [← Homeomorph.image_interior]
  exact h.image u.symm.continuous

theorem shrink_H {s : ℝ} (hs : 0 < s) : shrink s (H s) = frame 6 1 := by
  let u := Homeomorph.mulLeft₀ (s : ℂ) (by exact_mod_cast hs.ne')
  rw [← H_scale hs, H_one]
  exact u.toEquiv.symm_image_image _

/-- Signed permutation followed by a translation in axial coordinates. -/
def place (c : Fin 12) (p : ℝ × ℝ) : Iso :=
  (signedPerm c).trans (IsometryEquiv.addRight (E p))

theorem place_E (c : Fin 12) (p q : ℝ × ℝ) : place c p (E q) = E (perm c q + p) := by
  rw [place, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply, signedPerm_E, map_add]

/-- Inverse coordinate test for a finite tiling by congruent parallelograms. -/
theorem para_tiling {ι : Type*} {P : Set ℂ} {a b : ℝ}
    {f : ι → Iso} (u : ι → ℝ → ℝ → ℝ × ℝ)
    (undo : ∀ i x y, f i (E (u i x y)) = E (x,y))
    (cover : ∀ x y, E (x,y) ∈ P ↔
      ∃ i, (u i x y).1 ∈ Icc 0 a ∧ (u i x y).2 ∈ Icc 0 b)
    (apart : ∀ i j, i ≠ j → ∀ x y,
      (u i x y).1 ∈ Ioo 0 a → (u i x y).2 ∈ Ioo 0 b →
      (u j x y).1 ∈ Ioo 0 a → (u j x y).2 ∈ Ioo 0 b → False) :
    Tiling P (fun i => f i '' para a b) := by
  constructor
  · ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
    rw [mem_iUnion, cover]
    apply exists_congr
    intro i
    rw [← undo i, (f i).injective.mem_set_image, mem_para]
  · intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
    rw [← iso_int, ← undo i, (f i).injective.mem_set_image, interior_para] at hi
    rw [← iso_int, ← undo j, (f j).injective.mem_set_image, interior_para] at hj
    exact apart i j hij x y hi.1 hi.2 hj.1 hj.2

end Poly.HexPlane
