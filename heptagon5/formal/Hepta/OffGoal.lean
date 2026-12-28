module
public import Hepta.OffInput
public import Hepta.NoHub

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Dual

def All := ∀ s : ℕ, s ≤ 21 → Closed s .first []

variable (F : Model L)

theorem eliminate {s : ℕ} (h : Compass ρ) (hc : Closed s .first [])
    (he : F.ω=ρ^14) {x : ℝ} (hx : Segment.first.contains x)
    (hg : ∀ z, F.g z=F.g 0+(ρ^s * Arc.unit ρ x)*z) : False := by
  have hh := gap h (d:=14) (.inr rfl)
  rw [← he] at hh
  obtain ⟨hp,hc'⟩ := F.offset hh
  obtain ⟨t,ht,htc,htp⟩ := Axis.param h hc' hp
  apply hc (F:=F) (ρ:=ρ) (t:=⟨t,F.e⟩) _ hx (by intro y hy; contradiction)
  refine ⟨h,⟨ht,F.distance hp hc'⟩,htc,rfl,he,fun z => ?_⟩
  rw [hg,htp]
  change F.g 0 + _=(t.c:ℂ)+(F.g 0-F.c)+_
  rw [← htc,add_sub_cancel]

theorem oriented (hc : All) (h : Compass ρ) (he : F.ω=ρ^14)
    {u : ℂ} (hu : ‖u‖=1) (hg : ∀ z, F.g z=F.g 0+u*z) : False := by
  obtain ⟨i,w,hw,rfl⟩ := nearest h hu
  have hi : folded i ≤ 21 := by unfold folded;split <;> omega
  rcases power_pair h i with hh|hh
  · rw [hh] at hg
    exact eliminate F h (hc _ hi) he hw hg
  · rw [hh,map_pow,← unit_flip h w] at hg
    have ha : F.other.ω=(conj ρ)^14 := by change conj F.ω=_;rw [he,map_pow]
    exact eliminate F.other (reflect_axis h) (hc _ hi) ha (first_neg hw) hg

theorem exclude (hc : All) {u : ℂ} (hu : ‖u‖=1)
    (hg : ∀ z, F.g z=F.g 0+u*z) : False := by
  let ρ := root 42
  have h : Compass ρ := ⟨root_primitive (by decide),isolating⟩
  have hf : IsPrimitiveRoot (ρ^14) 3 := h.prim.pow (by decide) (by decide)
  obtain ⟨k,hk,hk'⟩ := hf.eq_pow_of_pow_eq_one F.cyc
  have hk0 : k ≠ 0 := by
    intro ht
    apply F.not_one
    rw [← hk',ht,pow_zero]
  have hh : k=1 ∨ k=2 := by omega
  rcases hh with rfl|rfl
  · rw [pow_one] at hk'
    exact oriented F hc h hk'.symm hu hg
  · have ho : F.other.ω = ρ^14 := by
      change conj F.ω = _
      rw [← hk',← pow_mul,← h.reverse 14 (14*2) rfl]
    exact oriented F.other hc h ho hu hg

end Dual
end Hepta.Offset

namespace Hepta

theorem not_five_of_dual (ha : Offset.Dual.All) : ¬ Five 7 := by
  intro h
  obtain ⟨M⟩ := h.only_hex
  exact Offset.Dual.exclude (M.model M.offset_real) ha
    (u:=-(M.F.u M.T.z:ℂ)) (by rw [norm_neg,Circle.norm_coe]) M.aim_slope

end Hepta

