module
public import Hepta.OffAll
public import Hepta.MixRadial
public import Hepta.Direct

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Model
variable (F : Model L)
open scoped Classical

/-- A point in the prototype whose reflection in g-coordinates is absent. -/
theorem unpaired {v : ℂ} (hv : ‖v‖=1) (hg : ∀ z, F.g z=F.g 0+v*z) :
    ∃ z ∈ L.P, F.g.symm (conj (F.g z)) ∉ L.P := by
  by_contra! h
  let d : Circle := ⟨v,by change v ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right,hv]⟩
  let a := d⁻¹*d⁻¹
  let b := v⁻¹*(conj (F.g 0)-F.g 0)
  have ht (z : ℂ) : b+(a:ℂ)*conj z = F.g.symm (conj (F.g z)) := by
    have hn : v≠0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    apply F.g.injective
    rw [IsometryEquiv.apply_symm_apply,hg,hg z,map_add,map_mul,← inv_eq_conj hv]
    rw [show (a:ℂ)=v⁻¹*v⁻¹ by unfold a;rw [Circle.coe_mul,Circle.coe_inv]]
    unfold b
    field_simp
    ring
  apply L.no_reverse_symmetry a b
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    simpa only [ht] using h w hw
  · intro hz
    refine ⟨_,⟨_,⟨_,h z hz,rfl⟩,rfl⟩,?_⟩
    change b+(a:ℂ)*conj (F.g.symm (conj (F.g z))) = z
    rw [ht,IsometryEquiv.apply_symm_apply,conj_conj,IsometryEquiv.symm_apply_apply]

theorem witness {v : ℂ} (hv : ‖v‖=1) (hg : ∀ z, F.g z=F.g 0+v*z) :
    ∃ (x : ℂ) (w : Germ L x) (u : Iso), F.diff w u 0≠0 := by
  obtain ⟨z,hz,hn⟩ := F.unpaired hv hg
  let a := L.f (F.perm 0)
  obtain ⟨w,hp⟩ := Germ.in_part L (F.perm 0) (p:=a z) ⟨z,hz,rfl⟩
  let u := a.symm.trans F.g
  have h₁ : F.q w u 0 false = true := by
    have e : u.trans F.g.symm=a.symm := by ext t : 1; simp [u]
    simp only [q,site_zero,e,present,decide_eq_true_eq]
    exact hp
  have h₂ : F.q w u 0 true = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    simp only [q,present,decide_eq_true_eq] at he
    have hh : (F.site u 0 true).trans F.g.symm (a z) ∈ L.P :=
      L.shape.closed.mem_of_tendsto
        (((F.site u 0 true).trans F.g.symm).continuous.continuousAt.mono_left w.near) he
    apply hn
    simpa [u,site_apply] using hh
  refine ⟨_,w,u,?_⟩
  rw [diff,h₁,h₂]
  decide

end Model
end Hepta.Offset

