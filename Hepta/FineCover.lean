module
public import Hepta.FineDual

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

def Covered (n a : ℕ) := ∀ i : ℕ, i≤21 → Clear ⟨n,a,30*i⟩ beginZone

variable {L : Layout 7} {n a : ℕ} (F : Fan L n)

theorem g_bound (hc : |F.c| ≤ 1) : ‖F.g 0-F.c‖≤4 := by
  have ha := F.bounded (F.perm 4)
  rw [F.middle] at ha
  have hb : ‖F.g 0‖≤2 := by cases h : F.rev <;> simpa [h] using ha
  have hh := norm_sub_le (F.g 0) (F.c:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  linarith

theorem apply_sector {i : ℕ} (h : Covered n a) (hi : i≤21)
    (hc : |F.c|≤1) (he : F.η=ζ^a) {x : ℝ} (hx : Segment.first.contains x)
    (hg : ∀ z, F.g z=F.g 0+(ρ^i*unit ρ x)*z) : False := by
  obtain ⟨t,ht,htc,htp⟩ := Axis.param main (by linarith : |F.c|≤6) (g_bound F hc)
  apply h i hi (F:=F) (t:=t) (x:=x) _ ⟨Box.initial ht,hx⟩
  refine ⟨ht,htc,he,fun z => ?_⟩
  change F.g z=t.leg ρ true+(ζ^(30*i)*unit ρ x)*z
  rw [hg,Param.leg,ite_eq_left rfl,htp,←htc,add_sub_cancel,pow_mul,thirtieth]

theorem apply_any (h : Covered n a) (hc : |F.c|≤1) (he : F.η=ζ^a)
    {u : ℂ} (hu : ‖u‖=1) (hg : ∀ z, F.g z=F.g 0+u*z) : False := by
  obtain ⟨i,x,hx,rfl⟩ := nearest main hu
  have hi : folded i ≤ 21 := by unfold folded;split <;> omega
  rcases power_pair main i with h₁|h₁
  · rw [h₁] at hg
    exact apply_sector F h hi hc he hx hg
  have h₂ : (dual F).other.η=ζ^a := by change conj (conj F.η)=_;rw [conj_conj,he]
  apply apply_sector (dual F).other h hi hc h₂ (first_neg hx)
  intro z
  change (dual F).g z=(dual F).g 0+_
  rw [dual_g,dual_g,map_zero,hg (conj z),h₁,map_add,map_mul,map_mul,conj_conj,conj_conj]
  simp [unit,den,flipAxis ρ main]

end Hepta.Fine
