module

public import Poly.AreaMotion

@[expose] public section

/-! The rotation subgroup has index at most two. It contains every
m-th root rotation when m is its order. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function
open scoped ComplexConjugate

variable {n k s : ℕ} (G : Subgroup Iso)

def rotations : Subgroup G where
  carrier := {g | ∃ u : Circle, ∀ z : ℂ, (g:Iso) z = u*z}
  one_mem' := ⟨1,by intro z; change z = (↑(1:Circle):ℂ)*z; simp⟩
  mul_mem' := by
    rintro g h ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,fun z => by rw [Subgroup.coe_mul,IsometryEquiv.mul_apply,hu,hv,
      Circle.coe_mul,mul_assoc]⟩
  inv_mem' := by
    rintro g ⟨u,hu⟩
    refine ⟨u⁻¹,fun z => ?_⟩
    apply (g:Iso).injective
    rw [Subgroup.coe_inv,IsometryEquiv.apply_inv_self,hu ((↑(u⁻¹):ℂ)*z),
      Circle.coe_inv,mul_inv_cancel_left₀ (Circle.coe_ne_zero u)]

def rotationOrder := Nat.card (rotations G)

private def coeff (g : rotations G) : Circle := Classical.choose g.property

private theorem coeff_spec (g : rotations G) (z : ℂ) :
    (g.val:Iso) z = (coeff G g:ℂ)*z := Classical.choose_spec g.property z

private theorem coeff_one (g : rotations G) : (coeff G g:ℂ) = (g.val:Iso) 1 := by
  rw [coeff_spec,mul_one]

private def rotHom : rotations G →* Circle where
  toFun := coeff G
  map_one' := Circle.ext (by rw [coeff_one,Circle.coe_one]; rfl)
  map_mul' := by
    intro g h
    apply Circle.ext
    rw [coeff_one,Circle.coe_mul]
    change ((g.val:Iso)*(h.val:Iso)) 1 = _
    rw [IsometryEquiv.mul_apply,coeff_spec G g,coeff_spec G h,mul_one]

theorem rotation_pos [Finite G] : 0 < rotationOrder G := Nat.card_pos

private theorem coeff_power (g : rotations G) :
    (coeff G g:ℂ) ^ rotationOrder G = 1 := by
  change (↑(rotHom G g):ℂ)^Nat.card (rotations G) = 1
  rw [← Circle.coe_pow,← map_pow,pow_card_eq_one',map_one,Circle.coe_one]

theorem rotation_mem [Finite G] {u : Circle} (hu : (u:ℂ)^rotationOrder G = 1) :
    (rotation u).toIsometryEquiv ∈ G := by
  classical
  let m := rotationOrder G
  let B := circleFiber m 1
  let f : rotations G → B := fun g => ⟨coeff G g,by
    rw [mem_circleFiber (rotation_pos G),Circle.coe_one,one_pow]
    exact coeff_power G _⟩
  have hi : Injective f := by
    intro g h he
    have hx : coeff G g = coeff G h := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    apply IsometryEquiv.ext
    intro z
    rw [coeff_spec G g,coeff_spec G h,hx]
  let : Fintype (rotations G) := Fintype.ofFinite _
  have hb : Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨hi,?_⟩
    rw [Fintype.card_coe,card_circleFiber (rotation_pos G),← Nat.card_eq_fintype_card,rotationOrder]
  have hu' : u ∈ B := by rw [mem_circleFiber (rotation_pos G),Circle.coe_one,one_pow]; exact hu
  obtain ⟨g,hg⟩ := hb.surjective ⟨u,hu'⟩
  have hx : coeff G g = u := congrArg Subtype.val hg
  have he : (g.val:Iso) = (rotation u).toIsometryEquiv := by
    apply IsometryEquiv.ext
    intro z
    rw [coeff_spec G g,hx]
    rfl
  exact he ▸ g.val.property

theorem rotation_mem_of_dvd [Finite G] (hd : s ∣ rotationOrder G) {u : Circle}
    (hu : (u:ℂ)^s = 1) : (rotation u).toIsometryEquiv ∈ G := by
  apply rotation_mem
  obtain ⟨j,hj⟩ := hd
  rw [hj,pow_mul,hu,one_pow]

theorem rotation_dvd : rotationOrder G ∣ Nat.card G :=
  (rotations G).card_subgroup_dvd_card

variable {G} {D : Dissection n k}

namespace Places

private theorem reversed (H : Places D G) (g : G) (hg : g ∉ rotations G) :
    ∀ z : ℂ, (g:Iso) z = (g:Iso) 1 * conj z := by
  have hc := H.center g g.property
  exact (centered_form hc).resolve_left fun h => hg ⟨phase g hc,h⟩

theorem index (H : Places D G) : (rotations G).index = 1 ∨ (rotations G).index = 2 := by
  by_cases he : rotations G = ⊤
  · left
    rw [he,Subgroup.index_top]
  · right
    obtain ⟨g,hg⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr he)
    apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    refine ⟨g,hg.2,fun h => ?_⟩
    by_cases hh : h ∈ rotations G
    · exact .inr hh
    left
    have hc := H.center _ (h*g).property
    refine ⟨phase (h*g) hc,fun z => ?_⟩
    change ((↑(h*g):Iso) z) = (↑(h*g):Iso) 1 * z
    rw [Subgroup.coe_mul,IsometryEquiv.mul_apply,IsometryEquiv.mul_apply,
      H.reversed h hh ((g:Iso) z),H.reversed h hh ((g:Iso) 1),H.reversed g hg.2 z,map_mul,conj_conj,mul_assoc]

theorem card (H : Places D G) :
    Nat.card G = rotationOrder G ∨ Nat.card G = 2 * rotationOrder G := by
  have h := (rotations G).card_mul_index
  rcases H.index with hi | hi
  · rw [hi,mul_one] at h
    exact .inl h.symm
  · rw [hi,mul_comm] at h
    exact .inr h.symm

theorem odd_part (H : Places D G) [Finite G] :
    ∃ s r t : ℕ, Odd s ∧ rotationOrder G = 2^r*s ∧ Nat.card G = 2^t*s := by
  obtain ⟨r,s,ho,hr⟩ := Nat.exists_eq_two_pow_mul_odd (rotation_pos G).ne'
  rcases H.card with hc | hc
  · exact ⟨s,r,r,ho,hr,hc.trans hr⟩
  · exact ⟨s,r,r+1,ho,hr,by rw [hc,hr,pow_succ',mul_assoc]⟩

end Places
end Poly.Area
