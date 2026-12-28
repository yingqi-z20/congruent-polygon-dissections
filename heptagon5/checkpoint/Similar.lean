import Hepta
import Mathlib.Topology.MetricSpace.DilationEquiv

/- Normalization of the geometric statement. The only scaling needed on
the prototype is scalar multiplication. Even for an arbitrary similarity
on the target, its composition with each placement and the reciprocal
scalar multiplication is an isometry, directly by distances. -/

open Set
namespace Hepta

theorem Polygonal.scale {P : Set Plane} (hp : Polygonal P) {r : ℝ} (hr : r ≠ 0) :
    Polygonal ((Homeomorph.smulOfNeZero (α := Plane) r hr) '' P) := by
  let A : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero r hr
  have hl : IsLinearMap ℝ A :=
    ⟨fun a b => smul_add r a b, fun c x => smul_comm r c x⟩
  have he (u : List Plane) :
      convexHull ℝ {p | p ∈ u.map A} = A '' convexHull ℝ {p | p ∈ u} := by
    rw [hl.image_convexHull]
    congr 1
    ext x
    exact List.mem_map
  obtain ⟨l,hn,hv,rfl⟩ := hp
  refine ⟨l.map (List.map A),by simpa using hn,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hu
    obtain ⟨ha,hb,hc⟩ := hv v hv'
    rw [List.length_map,he,← A.image_interior]
    exact ⟨ha,A.isClosedMap _ hb,hc.image A⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨u,hu,hx⟩ := mem_iUnion₂.mp hx
      apply mem_iUnion₂.mpr
      exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,by rw [he];exact ⟨x,hx,rfl⟩⟩
    · intro hz
      obtain ⟨u,hu,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rw [he] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      exact ⟨x,mem_iUnion₂.mpr ⟨_,hv,hx⟩,rfl⟩

theorem Dissects.normalize {T P : Set Plane} {f : Fin 5 → (Plane ≃ᵢ Plane)}
    {d : Plane ≃ᵈ Plane} (h : Dissects (d '' T) P f) :
    ∃ Q : Set Plane, ∃ g : Fin 5 → (Plane ≃ᵢ Plane), Dissects T Q g := by
  let r : ℝ := Dilation.ratio d.symm
  have hr : r ≠ 0 := NNReal.coe_ne_zero.mpr (Dilation.ratio_ne_zero _)
  have hn : 0 ≤ r := NNReal.coe_nonneg _
  let A : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero r hr
  let B := d.symm.toHomeomorph
  let g (i : Fin 5) : Plane ≃ᵢ Plane := {
    toEquiv := A.symm.toEquiv.trans ((f i).toEquiv.trans B.toEquiv)
    isometry_toFun := by
      refine isometry_iff_dist_eq.mpr fun x y => ?_
      obtain ⟨a,rfl⟩ := A.surjective x
      obtain ⟨b,rfl⟩ := A.surjective y
      change dist (d.symm (f i (A.symm (A a)))) (d.symm (f i (A.symm (A b)))) =
        dist (r • a) (r • b)
      rw [A.symm_apply_apply,A.symm_apply_apply,Dilation.dist_eq,(f i).dist_eq,
        dist_smul₀,Real.norm_eq_abs,abs_of_nonneg hn]
  }
  have eq (i : Fin 5) : g i '' (A '' P) = B '' (f i '' P) := by
    rw [image_image,image_image]
    congr 1
    ext x : 1
    change B (f i (A.symm (A x))) = _
    rw [A.symm_apply_apply]
  obtain ⟨hp,hc,ha⟩ := h
  refine ⟨A '' P,g,hp.scale hr,?_,?_⟩
  · simp_rw [eq]
    rw [← image_iUnion,hc,image_image]
    change (fun x => d.symm (d x)) '' T = T
    simp
  · intro i j hij
    rw [eq,eq,← B.image_interior,← B.image_interior]
    exact disjoint_image_of_injective B.injective (ha hij)

/-- Version independent of position, orientation and positive scale. -/
theorem not_five_similar (d : Plane ≃ᵈ Plane) :
    ¬ ∃ P : Set Plane, ∃ f : Fin 5 → (Plane ≃ᵢ Plane),
      Dissects (d '' polygon 7) P f := by
  rintro ⟨P,f,h⟩
  exact not_five h.normalize

#check Hepta.not_five_similar
#print axioms Hepta.Dissects.normalize
#print axioms Hepta.not_five_similar

end Hepta
