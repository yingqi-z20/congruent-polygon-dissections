module

public import Poly.TriAxisCore

@[expose] public section

/-! Transport to the reference triangle. A translation or half turn
survives every invertible affine change of coordinates. A symmetry
swapping the base vertices becomes reflection in the imaginary axis. -/
noncomputable section
namespace Poly.TriAxis
open Set Hepta TriGrid Complex
open scoped ComplexConjugate

variable {a b c u : ℂ} {P : Set ℂ} {f g : Iso} {k : ℕ}

private theorem affine_repr (e : (ℝ × ℝ) ≃ᵃ[ℝ] ℂ) (p : ℝ × ℝ) :
    e p = p.1 • (e (1,0) - e 0) + p.2 • (e (0,1) - e 0) + e 0 := by
  have h (x : ℝ × ℝ) : e x = e.linear x + e 0 := by
    simpa only [add_zero] using (show e (x+0) = e.linear x + e 0 from e.map_vadd 0 x)
  rw [h p,h (1,0),h (0,1),add_sub_cancel_right,add_sub_cancel_right,
    ← map_smul,← map_smul,← map_add]
  simp

theorem determined (ht : (interior (tri a b c)).Nonempty)
    {e e' : ℂ ≃ᵃ[ℝ] ℂ} (ha : e a = e' a) (hb : e b = e' b) (hc : e c = e' c) :
    ∀ z : ℂ, e z = e' z := by
  obtain ⟨q,h₀,h₁,h₂⟩ := coordinates ht
  intro z
  obtain ⟨p,rfl⟩ := q.surjective z
  change (q.trans e) p = (q.trans e') p
  rw [affine_repr,affine_repr (q.trans e')]
  simp only [AffineEquiv.trans_apply,h₀,h₁,h₂,ha,hb,hc]

theorem chart (ht : (interior (tri a b c)).Nonempty) :
    ∃ e : ℂ ≃ᵃ[ℝ] ℂ, e a = I ∧ e b = -1 ∧ e c = 1 ∧ e '' tri a b c = T := by
  have he : T = tri I (-1) 1 := by rw [T,tri,tri,insert_comm I,pair_comm I]
  obtain ⟨q,h₀,h₁,h₂⟩ := coordinates ht
  obtain ⟨r,g₀,g₁,g₂⟩ := coordinates (he ▸ T_thick : (interior (tri I (-1) 1)).Nonempty)
  let e := q.symm.trans r
  have ha : e a = I := by rw [← h₀]; simp [e,g₀]
  have hb : e b = -1 := by rw [← h₁]; simp [e,g₁]
  have hc : e c = 1 := by rw [← h₂]; simp [e,g₂]
  refine ⟨e,ha,hb,hc,?_⟩
  change e.toAffineMap '' convexHull ℝ _ = _
  rw [AffineMap.image_convexHull,AffineEquiv.coe_toAffineMap,image_insert_eq,
    image_insert_eq,image_singleton,ha,hb,hc,he]

theorem chart_symmetry (ht : (interior (tri a b c)).Nonempty)
    (hg : g a = a) (hg' : g b = c) (hg'' : g c = b)
    {e : ℂ ≃ᵃ[ℝ] ℂ} (ha : e a = I) (hb : e b = -1) (hc : e c = 1) :
    ∀ z : ℂ, e (g z) = -(conj (e z)) := by
  let s := (orient true false).toRealAffineIsometryEquiv.toAffineEquiv
  let r := g.toRealAffineIsometryEquiv.toAffineEquiv
  apply determined (e := r.trans e) (e' := e.trans s) ht
  · change e (g a) = -(conj (e a))
    simp [hg,ha]
  · change e (g b) = -(conj (e b))
    simp [hg',hb,hc]
  · change e (g c) = -(conj (e c))
    simp [hg'',hb,hc]

private theorem affine_add (e : ℂ ≃ᵃ[ℝ] ℂ) (x t : ℂ) :
    e (x+t) = e.linear t + e x := by
  rw [add_comm]
  exact e.map_vadd x t

private theorem affine_turn (e : ℂ ≃ᵃ[ℝ] ℂ) (x t : ℂ) :
    e (-x+t) = (e.linear t + e 0 + e 0) + -e x := by
  have h := affine_add e x (-x)
  rw [add_neg_cancel,map_neg] at h
  have he : e (-x) = -e.linear x + e 0 := by simpa using affine_add e 0 (-x)
  rw [affine_add,he]
  linear_combination -h

theorem parallel_pose (hf : Parallel f) (e : ℂ ≃ᵃ[ℝ] ℂ) :
    ∃ p : Pose, (∀ z, p.iso (e z) = e (f z)) ∧ p.x = p.y := by
  obtain ⟨t,h|h⟩ := hf
  · refine ⟨⟨false,false,e.linear t⟩,fun z => ?_,rfl⟩
    rw [h,affine_add]; rfl
  · refine ⟨⟨true,true,e.linear t + e 0 + e 0⟩,fun z => ?_,rfl⟩
    rw [h,affine_turn]; rfl

theorem axes_pose (hf : Axes u f) (hg : ∀ z, g z = u^2 * conj z + g 0)
    {e : ℂ ≃ᵃ[ℝ] ℂ} (he : ∀ z, e (g z) = -(conj (e z))) :
    ∃ p : Pose, ∀ z, p.iso (e z) = e (f z) := by
  rcases hf with h|⟨t,h|h⟩
  · obtain ⟨p,hp,_⟩ := parallel_pose h e
    exact ⟨p,hp⟩
  · refine ⟨⟨true,false,e.linear (t - g 0)⟩,fun z => ?_⟩
    rw [show f z = g z + (t - g 0) by rw [h,hg]; abel,affine_add,he]
    rfl
  · refine ⟨⟨false,true,e.linear (t + g 0) + e 0 + e 0⟩,fun z => ?_⟩
    rw [show f z = -g z + (t + g 0) by rw [h,hg]; abel,affine_turn,he,neg_neg]
    rfl

theorem affine_region (hp : Region P) (e : ℂ ≃ᵃ[ℝ] ℂ) : Region (e '' P) := by
  obtain ⟨K,hK,hk,rfl⟩ := hp
  refine ⟨_,hK.image (image e),?_,image_sUnion⟩
  rintro _ ⟨Q,hQ,rfl⟩
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := hk Q hQ
  refine ⟨⟨_,hV.image _,e.toAffineMap.image_convexHull V⟩,?_⟩
  let u := e.toContinuousAffineEquiv.toHomeomorph
  change (interior (u '' _)).Nonempty
  rw [← u.image_interior]
  exact hi.image _

def boardOfAffine {f : Fin k → Iso} (hp : Region P) (hi : (interior P).Nonempty)
    (hT : Tiling (tri a b c) (fun i => f i '' P)) {e : ℂ ≃ᵃ[ℝ] ℂ}
    (he : e '' tri a b c = T) (p : Fin k → Pose) (hf : ∀ i z, (p i).iso (e z) = e (f i z)) :
    Board k where
  P := e '' P
  p := p
  shape := affine_region hp e
  thick := by
    let u := e.toContinuousAffineEquiv.toHomeomorph
    change (interior (u '' P)).Nonempty
    rw [← u.image_interior]
    exact hi.image _
  tile := by
    rw [← he]
    simp_rw [image_image,hf]
    have h := hT.homeo e.toContinuousAffineEquiv.toHomeomorph
    simp only [image_image] at h
    exact h

end Poly.TriAxis
