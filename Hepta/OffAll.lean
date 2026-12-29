module
public import Hepta.OffCheck

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


def Verified := ∀ s : ℕ, s ≤ 21 → ∃ b : Certificate, b.check s

variable {L : Layout 7}
namespace Model
variable (F : Model L)

include F in
theorem bounded (i : Fin 5) : ‖L.f i 0‖ ≤ 2 := by
  obtain ⟨x,hx⟩ := L.thick
  have he (j : Fin 5) : ‖L.f j x‖ ≤ 1 := frame_disk (L.sub j ⟨x,interior_subset hx,rfl⟩)
  have hh := he (F.perm 0)
  rw [F.single] at hh
  have ht := dist_triangle (L.f i 0) (L.f i x) 0
  rw [IsometryEquiv.dist_eq,dist_zero_left,dist_zero_right,dist_zero_right] at ht
  linarith [he i]

theorem offset (h : 1 ≤ ‖F.ω-conj F.ω‖) : ‖F.g 0-F.c‖ ≤ 4 ∧ |F.c| ≤ 6 := by
  have ha := F.bounded (F.perm 2)
  have hb := F.bounded (F.perm 3)
  rw [F.before,← F.revω] at ha
  rw [F.after] at hb
  have hp : ‖F.g 0 - F.c‖ ≤ 4 := by
    have ht := (norm_sub_le _ _).trans (add_le_add hb ha)
    rw [add_sub_add_left_eq_sub,← sub_mul,norm_mul] at ht
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) h) (by linarith)
  refine ⟨hp,?_⟩
  have hh := norm_sub_le ((F.c:ℂ)+F.ω*(F.g 0-F.c)) (F.ω*(F.g 0-F.c))
  rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,norm_mul,F.unit,one_mul] at hh
  linarith

theorem distance (hp : ‖F.g 0-F.c‖ ≤ 4) (hc : |F.c|≤6) : |F.e| ≤ 16 := by
  have hm := F.bounded (F.perm 4)
  rw [F.middle] at hm
  have hr : ‖(F.c:ℂ)+F.e-(F.g 0-F.c)‖ ≤ 2 := by
    cases h : F.rev <;> simpa only [h,swapConj_true,swapConj_false,norm_conj] using hm
  have hd := norm_sub_le (F.g 0-F.c) (F.c:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hd
  have ht := norm_add_le ((F.c:ℂ)+F.e-(F.g 0-F.c)) (F.g 0-F.c-F.c)
  rw [show (F.c:ℂ)+F.e-(F.g 0-F.c)+(F.g 0-F.c-F.c)=(F.e:ℂ) by ring,
    Complex.norm_real,Real.norm_eq_abs] at ht
  linarith

theorem eliminate {s : ℕ} (h : Compass ρ) (hc : ∃ b : Certificate, b.check s)
    (he : F.ω=ρ^14) {x : ℝ} (hx : Segment.first.contains x)
    (hg : ∀ z, F.g z=F.g 0+(ρ^s * Arc.unit ρ x)*z) : False := by
  have hh := gap h (d:=14) (.inr rfl)
  rw [← he] at hh
  obtain ⟨hp,hc'⟩ := F.offset hh
  obtain ⟨t,ht,htc,htp⟩ := Axis.param h hc' hp
  obtain ⟨b,hb⟩ := hc
  apply Certificate.sound (F:=F) (ρ:=ρ) (t:=⟨t,F.e⟩) _ hx hb
  refine ⟨h,⟨ht,F.distance hp hc'⟩,htc,rfl,he,fun z => ?_⟩
  rw [hg,htp]
  change F.g 0 + _=(t.c:ℂ)+(F.g 0-F.c)+_
  rw [← htc,add_sub_cancel]

theorem oriented (hc : Verified) (h : Compass ρ) (he : F.ω=ρ^14)
    {u : ℂ} (hu : ‖u‖=1) (hg : ∀ z, F.g z=F.g 0+u*z) : False := by
  obtain ⟨i,w,hw,rfl⟩ := nearest h hu
  have hi : folded i ≤ 21 := by unfold folded;split <;> omega
  rcases power_pair h i with hh|hh
  · rw [hh] at hg
    exact F.eliminate h (hc _ hi) he hw hg
  · rw [hh,map_pow,← unit_flip h w] at hg
    have ha : F.other.ω=(conj ρ)^14 := by change conj F.ω=_;rw [he,map_pow]
    exact F.other.eliminate (reflect_axis h) (hc _ hi) ha (first_neg hw) hg

theorem impossible (hc : Verified) {u : ℂ} (hu : ‖u‖=1)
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
    exact F.oriented hc h hk'.symm hu hg
  · have ho : F.other.ω = ρ^14 := by
      change conj F.ω = _
      rw [← hk',← pow_mul,← h.reverse 14 (14*2) rfl]
    exact F.other.oriented hc h ho hu hg

end Model
end Hepta.Offset

