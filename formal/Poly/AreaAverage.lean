module

public import Poly.AreaRotations
public import Poly.Tiling

@[expose] public section

/-! Sum a dissection over a finite group of linear motions. Composition
of every group element with a placement permutes the group, up to the
translated part of the placement. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Diam

variable {n k s : ℕ} {D : Dissection n k} {G : Subgroup Iso}
  {d : ℂ} {P : Set ℂ}

theorem copies_pos (D : Dissection n k) : 0 < k := by
  obtain ⟨i,_⟩ := D.covered
    (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  exact Nat.zero_lt_of_lt i.isLt

theorem frame_region (D : Dissection n k) : Region (frame n 1) := by
  rw [← D.tiling.cover]
  exact region_iUnion D.region

theorem frame_thick (D : Dissection n k) : (interior (frame n 1)).Nonempty := by
  let i := (⟨0,copies_pos D⟩ : Fin k)
  exact (D.part_thick i).mono (interior_mono (D.sub i))

theorem totalArea_shift (hd : d ≠ 0) (hp : Region P) (t : ℂ) :
    totalArea d (shift t P) = totalArea d P := by
  unfold totalArea sliceArea
  rw [← sub_eq_zero, ← finsum_sub_distrib (ev_finite_angle (shift_region hp t) hd areaWeight)
    (ev_finite_angle hp hd areaWeight)]
  refine Eq.trans (finsum_congr ?_) (tip_weight_all hp hd (wedge t))
  exact fun y => sliceArea_shift hp (mul_ne_zero (Circle.coe_ne_zero y) hd) t

def orbit (G : Subgroup Iso) {P : Set ℂ} (hp : Region P) : Chain G where
  part g := (g:Iso) '' P
  weight _ := 1
  region g := hp.image g

variable [Fintype G]

theorem orbit_sum (G : Subgroup Iso) [Fintype G] (hp : Region P) (V : Set ℂ → ℂ) :
    (orbit G hp).value V = ∑ g : G, V ((g:Iso) '' P) := by
  simp [Chain.value,orbit]

theorem orbit_symmetric (hp : Region P) (hd : s ∣ rotationOrder G) :
    (orbit G hp).Symmetric s := by
  intro u hu d _ w
  rw [orbit_sum,orbit_sum]
  let h : G := ⟨(rotation u).toIsometryEquiv,rotation_mem_of_dvd G hd hu⟩
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  rw [turn,image_image]
  rfl

namespace Places
variable (H : Places D G)

include H in
theorem value (V : Set ℂ → ℂ)
    (hadd : ∀ {A : Fin k → Set ℂ} {T}, Tiling T A → (∀ i, Region (A i)) →
      (∑ i, V (A i)) = V T)
    (hshift : ∀ {P}, Region P → ∀ g ∈ G, ∀ i, V (shift (g (D.f i 0)) P) = V P) :
    k * (orbit G D.shape).value V = (orbit G (frame_region D)).value V := by
  have hi (i : Fin k) :
      (∑ g : G, V ((g:Iso) '' D.part i)) = (orbit G D.shape).value V := by
    let h : G := ⟨linear (D.f i),H.mem i⟩
    rw [orbit_sum]
    apply Fintype.sum_equiv (Equiv.mulRight h)
    intro g
    have he : (g:Iso) '' D.part i =
        shift ((g:Iso) (D.f i 0)) ((↑(g*h):Iso) '' D.P) := by
      rw [Dissection.part,shift,image_image,image_image]
      apply congrArg (fun f : ℂ → ℂ => f '' D.P)
      funext z
      change (g:Iso) (D.f i z) = (g:Iso) (D.f i 0) + (g:Iso) (linear (D.f i) z)
      rw [← centered_add (H.center _ g.property),← split_iso]
    rw [he,hshift (D.shape.image _) _ g.property i]
    rfl
  rw [orbit_sum G (frame_region D)]
  have ha (g : G) : V ((g:Iso) '' frame n 1) = ∑ i, V ((g:Iso) '' D.part i) :=
    (hadd (D.tiling.image _) (fun i => (D.region i).image _)).symm
  simp_rw [ha]
  rw [Finset.sum_comm]
  simp [hi,nsmul_eq_mul]

include H in
theorem frames_onShifts (L : Shifts s) (hn : 5 ≤ n)
    (hv : ∀ g ∈ G, crown n (g 1) ⊆ L.P) :
    (orbit G (frame_region D)).onShifts L := by
  intro d hd z hz
  by_contra he
  apply hz
  apply Finset.sum_eq_zero
  intro g _
  have hc := H.center g g.property
  have hw : tip ((g:Iso) '' frame n 1) z d = 0 := by
    rw [centered_frame hc]
    by_contra h
    exact he (hv g g.property (frame_vertex hn (Circle.norm_coe (phase g hc))
      (frame_body (by omega) (frame_thick D) (phase g hc)) hd h))
  change (1:ℤ) • tip ((g:Iso) '' frame n 1) z d = 0
  rw [hw,smul_zero]

include H in
theorem reduced (L : Shifts s) (hn : 5 ≤ n)
    (hv : ∀ g ∈ G, crown n (g 1) ⊆ L.P)
    (ht : ∀ g ∈ G, ∀ i, g (D.f i 0) ∈ L.P) : (orbit G D.shape).Reduced L := by
  intro d hd w hshift hw
  have hy := (orbit G (frame_region D)).reduced_of_onShifts L (H.frames_onShifts L hn hv)
    d hd w hshift hw
  have he := H.value (ev d w) (fun h p => ev_add hd w h p)
    (fun hp g hg i => hshift _ hp _ (ht g hg i))
  rw [hy] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (copies_pos D).ne')

include H in
theorem area_eq (hn : 5 ≤ n) (ho : Odd s) :
    (orbit G D.shape).value (totalArea (root n-1)) / (2*s:ℂ) =
      ((Nat.card G:ℂ)*n)/(s*k:ℂ) * (root n-(root n)⁻¹) := by
  have hpos : 0 < n := by omega
  have hd : root n-1 ≠ 0 := sub_ne_zero.mpr ((root_primitive hpos).ne_one (by omega))
  have he := H.value (totalArea (root n-1))
    (fun h p => (totalArea_stable hd).add h p) (fun hp _ _ _ => totalArea_shift hd hp _)
  have hv (g : G) : totalArea (root n-1) ((g:Iso) '' frame n 1) =
      (2*n:ℂ)*(root n-(root n)⁻¹) := by
    rw [centered_frame (H.center g g.property),frame_area hn _ (frame_body hpos (frame_thick D) _)]
  rw [orbit_sum G (frame_region D)] at he
  simp only [hv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at he
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (copies_pos D).ne'
  have hs : (s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  rw [div_mul_eq_mul_div,div_eq_div_iff (mul_ne_zero two_ne_zero hs) (mul_ne_zero hs hk)]
  linear_combination (s:ℂ) * he

end Places
end Poly.Area
