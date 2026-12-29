module
public import Hepta.TipCluster

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate
open Gr Petal Gap Mix Q42 Mix.Play
open scoped Classical
open Filter hiding pi
open Real (pi)

variable {M : Hub} {x y t r l : ℝ} {d : Circle} {p : ℂ}


/-- At one of two contacts it suffices to have all inward directions. -/
theorem Sole.other (a : M.Sole p) (hp : p^7=1) (hh : 9<M.h)
    (hd : d^M.h=1) {z A : ℂ} (hz : z∈M.L.P)
    (hf : ∀ w∈M.L.P, (M.c:ℂ)+d*w∈Hepta.frame 7 1)
    (he : (M.c:ℂ)+d*z=A) (ha : A^7=1) : ((M.u:ℂ)/d*A/p).re≤(Mix.ρ^6).re := by
  have hu : ‖(M.u:ℂ)/d*A/p‖=1 := by
    rw [norm_div,norm_mul,norm_div,Circle.norm_coe,Circle.norm_coe,unit7 hp,unit7 ha];norm_num
  have ht : ((M.u:ℂ)/d*A/p)⁻¹=(d:ℂ)/M.u*p/A := by
    have h₁ : A≠0 := by intro e; simp [e] at ha
    have h₂ : p≠0 := by intro e; simp [e] at hp
    field_simp
  rw [← conj_re ((M.u:ℂ)/d*A/p),← inv_eq_conj hu,ht]
  apply apart M.L hp ha (by rw [norm_div,Circle.norm_coe,Circle.norm_coe,div_one]) _
    (M.along 0 hz)
  · intro v
    filter_upwards [(M.q_pos v _).mp (a v)] with y hy
    have h := hf _ hy
    have ht := M.single ((M.L.f 0).symm y)
    rw [IsometryEquiv.apply_symm_apply] at ht
    rw [M.single,← he]
    convert h using 1
    field_simp
    linear_combination (d:ℂ)*ht
  intro h
  apply M.ratio_seven hh hd
  rw [← inv_div,inv_pow,h,inv_one]

structure Neighbours (M : Hub) : Prop where
  l : ∃ z∈M.L.P, (M.c:ℂ)+M.a*z=conj (V 1)
  r : ∃ z∈M.L.P, (M.c:ℂ)+M.b*z=V 1

theorem Normal.pull_first (a : M.Normal x y) (hc : 0<M.c) (hx : x<1/21) (hy : 4/5<y)
    (hcj : M.cluster (conj (V 1))) : M.Neighbours := by
  obtain ⟨v,hv⟩ := cluster_germ hcj
  obtain ⟨hl,hr⟩ := a.near_two hc hx hy v hv
  refine ⟨⟨_,M.carries v M.atRoot M.a⁻¹ false (by omega),?_⟩,
    ⟨_,M.carries v M.atRoot M.b true (by omega),?_⟩⟩
  · rw [swapConj_false,M.atRoot_apply,Circle.coe_inv,← mul_assoc,
      mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul,add_sub_cancel]
  rw [swapConj_true,M.atRoot_apply,map_mul,map_sub,conj_conj,conj_ofReal,
    ←inv_eq_conj (Circle.norm_coe _),←mul_assoc,
    mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul,add_sub_cancel]

def Avoids (x y t : ℝ) := (∀ k : ℤ, 1/7 < |t+x+1/7-k|) ∧ (∀ k : ℤ, 1/7 < |t+y-1/7-k|)

theorem avoid_ratio (ht : (M.crest t)^7=1) (hh : 9<M.h) (hd : d^M.h=1)
    {s : ℝ} (hp : p^7=1) (he : (tick s:ℂ)=p) (hr : tick r=d)
    (hc : ((M.u:ℂ)/d*p/M.crest t).re≤(Mix.ρ^6).re) (k : ℤ) :
    1/7 < |t+r-s-k| := by
  rw [← abs_neg]
  have hm : (tick (-(t+r-s-k)):ℂ)=(M.u:ℂ)/d*p/M.crest t := by
    rw [neg_sub,show (k:ℝ)-(t+r-s)=s-r-t-(-k:ℤ) by push_cast;ring,
      minus_int,tick_sub,tick_sub,hr,Circle.coe_div,Circle.coe_div,he,crest]
    field_simp
  apply outside_two
  · rw [hm];exact hc
  rw [hm,div_pow,mul_pow,hp,ht,mul_one,div_one]
  exact M.ratio_seven hh hd
end Hepta.Mirror.Hub
