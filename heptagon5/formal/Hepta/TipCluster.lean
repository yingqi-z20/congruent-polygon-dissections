module
public import Hepta.TipLines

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


theorem cluster_germ (hp : M.cluster p) :
    ∃ w : Germ M.L p, M.occ w M.atRoot 1=1 := by
  have hl (i : Fin 5) (hi : p∈M.L.part i) : ∃ w : Germ M.L p,
      (present w ((M.place M.atRoot 1 false).trans (M.L.f i).symm)).toNat=1 := by
    obtain ⟨w,hw⟩ := Germ.in_part M.L i hi
    refine ⟨w,?_⟩
    rw [M.id_site];simpa [present]
  rcases hp with he|he|he
  · obtain ⟨w,hw⟩ := hl 2 he
    rw [M.to_left] at hw
    refine ⟨w,?_⟩
    have h := M.occ_bound w M.atRoot 1
    change M.q w M.atRoot (1/M.a) false=1 at hw
    unfold occ at h ⊢;omega
  · obtain ⟨w,hw⟩ := hl 3 he
    rw [M.to_right] at hw
    refine ⟨w,?_⟩
    have h := M.occ_bound w M.atRoot 1
    change M.q w M.atRoot (1/M.b) false=1 at hw
    unfold occ at h ⊢;omega
  obtain ⟨w,hw⟩ := hl 4 he
  rw [M.to_third,Bool.false_xor] at hw
  refine ⟨w,?_⟩
  have h := M.occ_bound w M.atRoot 1
  change M.q w M.atRoot 1 M.rev=1 at hw
  unfold occ at h ⊢;omega

theorem cluster_flip (hp : M.cluster p) : M.cluster (conj p) := by
  obtain ⟨w,hw⟩ := cluster_germ hp
  have h := M.balance w M.atRoot 1
  rw [hw,one_mul,one_mul] at h
  have hl (d : Circle) (h₀ : 0<M.q w M.atRoot d true) :
      conj ((d:ℂ)*(p-M.c))∈M.L.P := by
    simpa [M.atRoot_apply] using M.carries w M.atRoot d true h₀
  by_cases ha : 0<M.q w M.atRoot M.a true
  · refine Or.inl ⟨_,hl M.a ha,?_⟩
    rw [M.left,map_mul,←inv_eq_conj (Circle.norm_coe _),←mul_assoc,
      mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul,map_sub,conj_ofReal,add_sub_cancel]
  by_cases hb : 0<M.q w M.atRoot M.b true
  · refine Or.inr (.inl ⟨_,hl M.b hb,?_⟩)
    rw [M.right,map_mul,←inv_eq_conj (Circle.norm_coe _),←mul_assoc,
      mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul,map_sub,conj_ofReal,add_sub_cancel]
  refine Or.inr (.inr ⟨_,M.carries w M.atRoot 1 (!M.rev) (by omega),?_⟩)
  rw [M.third,M.atRoot_apply]
  cases M.rev <;> simp

theorem vertex_inv (i : ℕ) : (conj (V i))^7=1 := by rw [←map_pow,vertex_seven,map_one]

theorem near_empty (hc : 0<M.c) (w : Germ M.L (conj (V 1))) (hl : 0<t) (hu : t<2/7) :
    M.occ w M.atRoot (tick t)≠1 := by
  intro ho
  have he := M.hit w M.atRoot (tick t) (by omega)
  rw [M.atRoot_apply,v1,← ray_neg] at he
  have hh := disk_sine (unit_ray _) hl (by linarith) he
  have hv := nonneg_of_mul_nonneg_right hh hc
  rw [mul_sub,← ray_add,sub_im,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,
    ray_imag,ray_imag,show (t+ -(2/7))*pi= -((2/7-t)*pi) by ring,Real.sin_neg] at hv
  linarith only [hv,sin_turn (show 0<2/7-t by linarith) (by linarith),
    mul_pos (sin_turn hl (by linarith)) hc]

theorem Normal.near_two (a : M.Normal x y) (hc : 0<M.c) (hx : x<1/21) (hy : 4/5<y)
    (w : Germ M.L (conj (V 1))) (ho : M.occ w M.atRoot 1=1) :
    M.q w M.atRoot M.a⁻¹ false=1 ∧ M.q w M.atRoot M.b true=1 := by
  apply M.two_columns w M.atRoot a.mix ho
  · rw [← a.ha]; exact near_empty hc w a.xp (by linarith)
  have hb : tick (1-y)=M.b⁻¹ := by rw [tick_sub,tick_one,a.hb,one_div]
  rw [← hb]
  exact near_empty hc w (by linarith [a.bounded,a.xp]) (by linarith)

end Hepta.Mirror.Hub
