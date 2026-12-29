module
public import Hepta.ArcApprox

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


theorem first_neg {x : ℝ} (hx : Segment.first.contains x) : Segment.first.contains (-x) := by
  norm_num [Segment.contains,Segment.first,eval,D] at hx ⊢
  constructor <;> linarith

theorem unit_flip (h : Compass ρ) (x : ℝ) : unit (conj ρ) (-x) = unit ρ x := by
  have hv : vertical (conj ρ) = -vertical ρ := by rw [← flipAxis ρ h]; simp [vertical]
  simp [unit,den,hv]

variable {n : ℕ} {L : Layout 7}

theorem eliminate {s : Setup} (h : Compass ρ) (hc : Clear s beginZone)
    (F : Fan L s.n) (hd : s.arc=7 ∨ s.arc=14) (he : F.η=ρ^s.arc)
    {x : ℝ} (hx : Segment.first.contains x)
    (hg : ∀ z, F.g z=F.g 0+(ρ^s.h * unit ρ x)*z) : False := by
  have hh := gap h hd
  rw [← he] at hh
  obtain ⟨hp,hc'⟩ := F.offset hh
  obtain ⟨t,ht,htc,htp⟩ := Axis.param h hc' hp
  apply hc (F:=F) (ρ:=ρ) (t:=t) (x:=x) _ ⟨Box.initial ht,hx⟩
  refine ⟨h,ht,htc,he,fun z => ?_⟩
  rw [hg,Param.leg,ite_eq_left rfl,htp,← htc,add_sub_cancel]

theorem folded_out {d i : ℕ} (h : Compass ρ) (hc : Clear ⟨n,d,folded i⟩ beginZone)
    (F : Fan L n) (hd : d=7 ∨ d=14) (he : F.η=ρ^d)
    {x : ℝ} (hx : Segment.first.contains x)
    (hg : ∀ z, F.g z=F.g 0+(ρ^i * unit ρ x)*z) : False := by
  rcases power_pair h i with hh|hh
  · rw [hh] at hg
    exact eliminate h hc F hd he hx hg
  · rw [hh,map_pow,← unit_flip h x] at hg
    have ha : F.other.η=(conj ρ)^d := by change conj F.η=_;rw [he,map_pow]
    exact eliminate (reflect_axis h) hc F.other hd ha (first_neg hx) hg

def Proof3 := ∀ i : ℕ, i ≤ 7 → Clear ⟨3,14,i⟩ beginZone
def Proof6 := ∀ i : ℕ, i ≤ 21 → Clear ⟨6,7,i⟩ beginZone

theorem thirds_oriented (hc : Proof3) (h : Compass ρ) (F : Fan L 3) (hr : F.rev=false)
    (he : F.η=ρ^14) {u : ℂ} (hu : ‖u‖=1) (hg : ∀ z, F.g z=F.g 0+u*z) : False := by
  obtain ⟨i,w,hw,rfl⟩ := nearest h hu
  have h₁ := F.cycle_slope hr hg
  rw [he,← mul_assoc,← pow_add] at h₁
  have h₂ := (F.cycle hr).cycle_slope rfl h₁
  rw [show (F.cycle hr).η = ρ^14 from he,← mul_assoc,← pow_add] at h₂
  rcases thirds i with hi|hi|hi
  · exact folded_out h (hc _ hi) F (.inr rfl) he hw hg
  · exact folded_out h (hc _ hi) (F.cycle hr) (.inr rfl) he hw h₁
  · exact folded_out h (hc _ hi) ((F.cycle hr).cycle rfl) (.inr rfl) he hw h₂

theorem block3 (hc : Proof3) (F : Fan L 3) (hr : F.rev=false)
    (he : IsPrimitiveRoot F.η 3) {u : ℂ} (hu : ‖u‖=1)
    (hg : ∀ z, F.g z = F.g 0+u*z) : False := by
  let ρ := root 42
  have h : Compass ρ := ⟨root_primitive (by decide),isolating⟩
  have hf : IsPrimitiveRoot (ρ^14) 3 := h.prim.pow (by decide) (by decide)
  obtain ⟨k,hk,hk'⟩ := hf.eq_pow_of_pow_eq_one F.cyc
  have hk0 : k ≠ 0 := by
    intro ht
    apply he.ne_one (by decide)
    rw [← hk',ht,pow_zero]
  have hh : k=1 ∨ k=2 := by omega
  rcases hh with rfl|rfl
  · rw [pow_one] at hk'
    exact thirds_oriented hc h F hr hk'.symm hu hg
  · have ho : F.other.η = ρ^14 := by
      change conj F.η = _
      rw [← hk',← pow_mul,← h.reverse 14 (14*2) rfl]
    exact thirds_oriented hc h F.other hr ho hu hg

theorem block6 (hc : Proof6) (F : Fan L 6) (he : IsPrimitiveRoot F.η 6)
    {u : ℂ} (hu : ‖u‖=1) (hg : ∀ z, F.g z = F.g 0+u*z) : False := by
  let ρ := root 42
  have h : Compass ρ := ⟨root_primitive (by decide),isolating⟩
  obtain ⟨i,w,hw,rfl⟩ := nearest h hu
  have hi : folded i ≤ 21 := by unfold folded;split <;> omega
  have hf : IsPrimitiveRoot (ρ^7) 6 := h.prim.pow (by decide) (by decide)
  obtain ⟨k,hk,hk'⟩ := hf.eq_pow_of_pow_eq_one F.cyc
  have hv (j : ℕ) (hn : 6 ∣ k*j) : 6 ∣ j := he.dvd_of_pow_eq_one _
    (by rw [← hk',← pow_mul]; exact (hf.pow_eq_one_iff_dvd _).mpr hn)
  have hh : k=1 ∨ k=5 := by
    have h₁ := hv 2
    have h₂ := hv 3
    omega
  rcases hh with rfl|rfl
  · rw [pow_one] at hk'
    exact folded_out h (hc _ hi) F (.inl rfl) hk'.symm hw hg
  · have ho : F.other.η = ρ^7 := by
      change conj F.η = _
      rw [← hk',← pow_mul,← h.reverse 7 (7*5) rfl]
    exact folded_out h (hc _ hi) F.other (.inl rfl) ho hw hg

end Hepta.Arc

