module
public import Hepta.Compass
public import Hepta.Germ

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set Finset

theorem frame_disk {p : ℂ} (hp : p ∈ frame 7 1) : ‖p‖ ≤ 1 := by
  have hs : crown 7 1 ⊆ Metric.closedBall (0:ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (crown_unit (by decide) (norm_one : ‖(1:ℂ)‖ = 1) hz).le
  simpa [Metric.mem_closedBall] using convexHull_min hs (convex_closedBall _ _) hp

theorem spin_frame {p r : ℂ} (hr : r^7 = 1) :
    r*p ∈ frame 7 1 ↔ p ∈ frame 7 1 := by
  have he : r ≠ 0 := fun h => by simp [h] at hr
  have aux (z w : ℂ) (hz : z^7 = 1) (hw : w ∈ frame 7 1) : z*w ∈ frame 7 1 := by
    have hs : crown 7 1 ⊆ {x | z*x ∈ frame 7 1} := fun x hx =>
      subset_convexHull ℝ _ (crown_mul (show z^7=(1:ℂ)^7 by rw [hz,one_pow]) hx)
    apply convexHull_min hs _ hw
    intro x hx y hy a b ha hb hab
    change z*(a • x+b • y) ∈ frame 7 1
    rw [mul_add,mul_smul_comm,mul_smul_comm]
    exact (convex_convexHull ℝ _) hx hy ha hb hab
  exact ⟨fun h => by simpa [he] using aux r⁻¹ (r*p) (by simp [hr]) h,aux r p hr⟩

theorem zero_frame : 0 ∈ frame 7 1 := by
  have h := root_primitive (by decide : 0 < 7)
  have hs := h.geom_sum_eq_zero (by decide)
  have he := (convex_convexHull ℝ (crown 7 1)).sum_mem
    (t:=range 7) (w:=fun _ => (1:ℝ)/7) (z:=fun j => root 7^j)
    (fun _ _ => by norm_num) (by norm_num)
    (fun j _ => subset_convexHull ℝ _ (show (root 7^j)^7=(1:ℂ)^7 by rw [root_pow_n (by decide),one_pow]))
  rwa [← Finset.smul_sum,hs,smul_zero] at he

theorem frame_triangle {u v : ℝ} {r : ℂ} (hr : r^7=1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u+v ≤ 1) : u • (1:ℂ) + v • r ∈ frame 7 1 := by
  have h := (convex_convexHull ℝ (crown 7 1)).sum_mem
    (t:=(univ : Finset (Fin 3))) (w:=![u,v,1-(u+v)]) (z:=![(1:ℂ),r,0])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by rw [Fin.sum_univ_three]; simp)
    (by
      intro i _
      fin_cases i
      · exact subset_convexHull ℝ (crown 7 1) (show (1:ℂ)^7=1^7 from rfl)
      · exact subset_convexHull ℝ (crown 7 1) (show r^7=(1:ℂ)^7 by rw [hr,one_pow])
      · exact zero_frame)
  simpa [frame,Fin.sum_univ_three] using h

namespace Compass
variable {ρ : ℂ} (h : Compass ρ)
include h

theorem seventh : IsPrimitiveRoot (ρ^6) 7 := h.prim.pow (by decide) rfl

theorem corner (j : ℕ) : (ρ^(6*j))^7=1 := by
  rw [pow_mul,← pow_mul,mul_comm,pow_mul,h.seventh.pow_eq_one,one_pow]

theorem reverse (i j : ℕ) (hij : i+j=42) : ρ^i = conj (ρ^j) := by
  rw [← inv_eq_conj (h.un j)]
  apply mul_right_cancel₀ (pow_ne_zero j (h.prim.ne_zero (by decide)))
  rw [← pow_add,hij,h.prim.pow_eq_one,inv_mul_cancel₀ (pow_ne_zero _ (h.prim.ne_zero (by decide)))]

theorem halfbounds : 0 < (ρ^3).re ∧ (ρ^3).re < 1 := by
  have ht := abs_le.mp (h.estimate 3)
  norm_num [H,C] at ht
  constructor <;> linarith

theorem support (i : ℕ) (hi : i%6=3) : (ρ^i).re ≤ (ρ^3).re := by
  rw [← pow_mod_eq h.prim.pow_eq_one i]
  have ht : ∀ j : Fin 42, j.val%6=3 → j.val=3 ∨ j.val=39 ∨ C j.val+2 ≤ C 3 := by
    decide +kernel
  have hm : i%42 < 42 := Nat.mod_lt _ (by decide)
  rcases ht ⟨i%42,hm⟩ (by change i%42%6=3; omega) with he|he|he
  · rw [show i%42=3 from he]
  · rw [show i%42=39 from he,h.reverse 39 3 rfl,conj_re]
  · have ha := abs_le.mp (h.estimate i)
    have hb := abs_le.mp (h.estimate 3)
    have hc : (C (i%42):ℝ)+2 ≤ C 3 := by exact_mod_cast (show C (i%42)+2 ≤ C 3 from he)
    rw [pow_mod_eq h.prim.pow_eq_one i]
    apply le_of_mul_le_mul_right _ Hpos
    change -1 ≤ (ρ^3).re*H-C 3 ∧ _ at hb
    linarith

theorem cap {p : ℂ} (hp : p ∈ frame 7 1) (j : ℕ) :
    (ρ^(6*j+3)*p).re ≤ (ρ^3).re := by
  have hs : crown 7 1 ⊆ {x : ℂ | (ρ^(6*j+3)*x).re ≤ (ρ^3).re} := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := h.seventh.eq_pow_of_pow_eq_one
      ((show x^7=1^7 from hx).trans (one_pow 7))
    simp only [mem_ofPred_eq,← pow_mul,← pow_add]
    exact h.support _ (by omega)
  apply convexHull_min hs _ hp
  intro x hx y hy a b ha hb hab
  change (ρ^(6*j+3)*(a • x+b • y)).re ≤ _
  rw [mul_add,mul_smul_comm,mul_smul_comm,add_re,smul_re,smul_re,smul_eq_mul,smul_eq_mul]
  simp only [mem_ofPred_eq] at hx hy
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,hab,one_mul])

end Compass
end Hepta.Q42

