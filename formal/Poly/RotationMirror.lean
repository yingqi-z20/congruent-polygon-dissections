module

public import Poly.RotationCorner
public import Poly.OrbitGroupsBasic

@[expose] public section

/-! A rotationally invariant region can be placed inside its own regular
hull in at most two distinct ways, related by a reflection. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex OrbitGroups Common
open scoped ComplexConjugate

variable {n k : ℕ} {P : Set ℂ} {c : ℂ} {w : ℝ}

/-- Reflection across the horizontal line through the centre. -/
def mirror (c z : ℂ) := c + conj (z-c)

theorem Symmetric.turn (h : Symmetric n c P) (hn : 0 < n)
    {u : ℂ} (hu : u ∈ crown n 1) : (fun z => c+u*(z-c)) '' P = P := by
  refine Subset.antisymm (image_subset_iff.mpr (h _ hu)) ?_
  intro z hz
  have hu' := crown_ne hu hn one_ne_zero
  refine ⟨_,h _ (crown_div one_ne_zero (show (1:ℂ) ∈ crown n 1 from rfl) hu) z hz,?_⟩
  dsimp
  rw [add_sub_cancel_left,one_div,mul_inv_cancel_left₀ hu',add_sub_cancel]

private theorem motion (hn : 3 ≤ n) (hw : 0 < w) (g : Iso)
    (hg : g '' (IsometryEquiv.addLeft c '' frame n w) ⊆ IsometryEquiv.addLeft c '' frame n w) :
    ∃ u ∈ crown n 1, ∃ b : Bool, ∀ z, g z = c + u * (if b then conj (z-c) else z-c) := by
  have hn' : 0 < n := by omega
  have hw' : (w:ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  let f := scaledIso hw' ((IsometryEquiv.addLeft c).trans (g.trans (IsometryEquiv.subRight c)))
  have hf (z) : f z = (w:ℂ)⁻¹ * (g (c + (w:ℂ)*z) - c) := rfl
  have hs : f '' frame n 1 ⊆ frame n 1 := by
    rw [← scale_frame n hw'] at hg
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hg ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    change c + (w:ℂ)*y = g (c + (w:ℂ)*x) at he
    rwa [hf,← he,add_sub_cancel_left,inv_mul_cancel_left₀ hw']
  have hstable : Stable n (frame n 1) := fun _ h => h
  have he := hstable.unique hn (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl)) f hs
  obtain ⟨a,ha⟩ := sym_exists hn' f (center_fixed hn f he) he
  refine ⟨root n ^ a.2.val,sec_vertex hn' _,a.1,?_⟩
  intro z
  have hx := congrArg (fun h : Iso => h ((z-c)/(w:ℂ))) ha.symm
  rw [hf,mul_div_cancel₀ _ hw',add_sub_cancel,sym_apply,inv_mul_eq_div,div_eq_iff hw'] at hx
  rw [← sub_eq_iff_eq_add',hx]
  by_cases hb : a.1 = true <;> simp [hb] <;> field_simp

/-- A translated regular hull admits at most the original region and its
mirror image. The containing hull need not be filled. -/
theorem Symmetric.two_images (h : Symmetric n c P) (hn : 3 ≤ n) (hw : 0 < w)
    (hp : convexHull ℝ P = IsometryEquiv.addLeft c '' frame n w) (g : Iso)
    (hs : g '' P ⊆ convexHull ℝ P) : g '' P = P ∨ g '' P = mirror c '' P := by
  have hg : g '' (IsometryEquiv.addLeft c '' frame n w) ⊆ IsometryEquiv.addLeft c '' frame n w := by
    rw [← hp,iso_hull]
    exact convexHull_min hs (convex_convexHull _ _)
  obtain ⟨u,hu,b,hg⟩ := motion hn hw g hg
  cases b
  · left
    rw [funext hg]
    exact h.turn (by omega) hu
  · right
    have he : ⇑g = mirror c ∘ (fun z => c + conj u * (z-c)) := by
      funext z
      simp only [hg z,↓reduceIte,Function.comp_apply,mirror,add_sub_cancel_left,map_mul,conj_conj]
    rw [he,image_comp,h.turn (by omega) (conj_mem hu)]

private theorem two_card {α β : Type} [Fintype α] (f : α → β)
    (hi : Function.Injective f) (a b : β) (h : ∀ i, f i = a ∨ f i = b) :
    Fintype.card α ≤ 2 := by
  classical
  let g (i) := decide (f i = a)
  have hginj : Function.Injective g := by
    intro i j he
    apply hi
    by_cases ha : f i = a
    · have h' : f j = a := of_decide_eq_true (he ▸ (decide_eq_true ha) : g j = true)
      exact ha.trans h'.symm
    have hb : f j ≠ a := fun h' => ha (of_decide_eq_true (he.symm ▸ (decide_eq_true h') : g i = true))
    exact ((h i).resolve_left ha).trans ((h j).resolve_left hb).symm
  simpa using Fintype.card_le_of_injective g hginj

/-- Any family of distinct copies in the same hull has at most two members. -/
theorem Symmetric.card_le_two {ι : Type} [Fintype ι] (h : Symmetric n c P)
    (hn : 3 ≤ n) (hw : 0 < w) (hp : convexHull ℝ P = IsometryEquiv.addLeft c '' frame n w)
    (g : ι → Iso) (hi : Function.Injective fun i => g i '' P)
    (hs : ∀ i, g i '' P ⊆ convexHull ℝ P) : Fintype.card ι ≤ 2 :=
  two_card _ hi P (mirror c '' P) (fun i => h.two_images hn hw hp _ (hs i))

end Poly.Rotation
