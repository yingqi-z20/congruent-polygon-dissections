module

public import Poly.TriGrid
public import Hepta.Additive
public import Hepta.Balance

@[expose] public section

/-! Three support coordinates for the equilateral triangle. The formulae
are invariant under interchanging the two nontrivial cube roots. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex
open scoped ComplexConjugate

abbrev T := frame 3 1
abbrev ω := root 3

structure Third (u : ℂ) : Prop where
  cube : u^3 = 1
  ne_one : u ≠ 1

theorem omega_third : Third ω :=
  ⟨(root_primitive (by decide : 0 < 3)).pow_eq_one,
    (root_primitive (by decide : 0 < 3)).ne_one (by decide)⟩

def B (u z : ℂ) := (u*z).re
def C (u z : ℂ) := (u^2*z).re

@[simp] theorem B_add (u z w : ℂ) : B u (z+w) = B u z + B u w := by simp [B,mul_add]
@[simp] theorem C_add (u z w : ℂ) : C u (z+w) = C u z + C u w := by simp [C,mul_add]
@[simp] theorem B_sub (u z w : ℂ) : B u (z-w) = B u z - B u w := by simp [B,mul_sub]
@[simp] theorem C_sub (u z w : ℂ) : C u (z-w) = C u z - C u w := by simp [C,mul_sub]
@[simp] theorem B_neg (u z : ℂ) : B u (-z) = -B u z := by simp [B]
@[simp] theorem C_neg (u z : ℂ) : C u (-z) = -C u z := by simp [C]
@[simp] theorem B_smul (u z : ℂ) (a : ℝ) : B u (a • z) = a * B u z := by
  rw [B,mul_smul_comm,smul_re,smul_eq_mul,B]
@[simp] theorem C_smul (u z : ℂ) (a : ℝ) : C u (a • z) = a * C u z := by
  rw [C,mul_smul_comm,smul_re,smul_eq_mul,C]

namespace Third
variable {u : ℂ} (h : Third u)
include h

theorem unit : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one h.cube (by decide)
theorem ne : u ≠ 0 := norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero)
theorem norm : normSq u = 1 := by rw [normSq_eq_norm_sq,h.unit,one_pow]

theorem eqn : u^2 + u + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne_one)
  linear_combination h.cube

theorem fourth : u^4 = u := by rw [show 4 = 3+1 from rfl,pow_succ,h.cube,one_mul]

theorem inv : conj u = u^2 := by
  rw [← inv_eq_conj h.unit]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ',h.cube])

theorem square : Third (u^2) := by
  refine ⟨by rw [← pow_mul,mul_comm,pow_mul,h.cube,one_pow],?_⟩
  intro he
  exact h.ne_one (by rw [← h.fourth,show 4 = 2*2 from rfl,pow_mul,he,one_pow])

theorem cases : u = ω ∨ u = ω^2 := by
  obtain ⟨j,hj,he⟩ := (root_primitive (by decide : 0 < 3)).eq_pow_of_pow_eq_one h.cube
  interval_cases j
  · exact (h.ne_one (by simpa using he.symm)).elim
  · exact Or.inl (by simpa using he.symm)
  · exact Or.inr he.symm

theorem real : u.re = -1/2 := by
  have h₁ := congrArg Complex.re h.eqn
  rw [← h.inv] at h₁
  simp only [add_re,conj_re,one_re,zero_re] at h₁
  linarith

theorem B_one : B u 1 = -1/2 := by rw [B,mul_one,h.real]
theorem C_one : C u 1 = -1/2 := by rw [C,mul_one,h.square.real]

omit h in
theorem B_rot (z : ℂ) : B u (u*z) = C u z := by
  rw [B,C,← mul_assoc,← pow_two]

theorem C_rot (z : ℂ) : C u (u*z) = z.re := by
  rw [C,← mul_assoc,← pow_succ,h.cube,one_mul]

theorem B_rot₂ (z : ℂ) : B u (u^2*z) = z.re := by
  rw [B,← mul_assoc,← pow_succ',h.cube,one_mul]

theorem C_rot₂ (z : ℂ) : C u (u^2*z) = B u z := by
  rw [C,← mul_assoc,← pow_add,h.fourth,B]

theorem C_swap (z : ℂ) : C (u^2) z = B u z := by
  rw [C,← pow_mul,h.fourth,B]

theorem total (z : ℂ) : z.re + B u z + C u z = 0 := by
  have he : z + u*z + u^2*z = 0 := by linear_combination z*h.eqn
  rw [B,C,← add_re,← add_re,he,zero_re]

theorem norm_coords (z : ℂ) : 3*normSq z = 2*(z.re^2 + B u z^2 + C u z^2) := by
  have he : z^2 + (u*z)^2 + (u^2*z)^2 = 0 := by
    rw [mul_pow,mul_pow,← pow_mul,h.fourth]
    linear_combination z^2*h.eqn
  have e := congrArg Complex.re he
  have h₁ : normSq (u*z) = normSq z := by rw [normSq_mul,h.norm,one_mul]
  have h₂ : normSq (u^2*z) = normSq z := by rw [normSq_mul,h.square.norm,one_mul]
  have sqre (x : ℂ) : (x^2).re = x.re^2 - x.im^2 := by rw [sq,mul_re,sq,sq]
  simp only [add_re,sqre,zero_re] at e
  simp only [normSq_apply] at h₁ h₂
  rw [normSq_apply,B,C]
  linear_combination -e - h₁ - h₂

theorem same {x y : ℂ} (he : x.re = y.re) (hf : C u x = C u y) : x = y := by
  have hg : B u x = B u y := by linarith [h.total x,h.total y]
  have hh := h.norm_coords (x-y)
  rw [sub_re,B_sub,C_sub,he,hf,hg] at hh
  exact sub_eq_zero.mp (normSq_eq_zero.mp (by linarith))

theorem frame : T = convexHull ℝ {1,u,u^2} := by
  rw [T,TriGrid.frame_three (show (1:ℂ) ∈ crown 3 1 from rfl),TriGrid.tri,one_mul,one_mul]
  rcases h.cases with rfl|hu
  · rfl
  rw [hu,← pow_mul,omega_third.fourth,pair_comm ω]

theorem mem (z : ℂ) : z ∈ T ↔ -1/2 ≤ z.re ∧ -1/2 ≤ B u z ∧ -1/2 ≤ C u z := by
  rw [h.frame]
  constructor
  · let W := {x : ℂ | -1/2 ≤ x.re ∧ -1/2 ≤ B u x ∧ -1/2 ≤ C u x}
    have hs : ({1,u,u^2} : Set ℂ) ⊆ W := by
      intro x hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · norm_num [W,h.B_one,h.C_one]
      · simp only [W,mem_ofPred_eq,B,C,← pow_two,← pow_succ,h.real,h.square.real,h.cube]
        norm_num
      · simp only [W,mem_ofPred_eq,B,C,← pow_succ',← pow_add,h.real,h.square.real,h.cube,h.fourth]
        norm_num
    have hc : Convex ℝ W := by
      rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb he
      simp only [W,mem_ofPred_eq,add_re,smul_re,smul_eq_mul,B_add,B_smul,C_add,C_smul]
      refine ⟨?_,?_,?_⟩
      · linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
      · linarith [mul_le_mul_of_nonneg_left hx' ha,mul_le_mul_of_nonneg_left hy' hb]
      · linarith [mul_le_mul_of_nonneg_left hx'' ha,mul_le_mul_of_nonneg_left hy'' hb]
    exact fun hz => convexHull_min hs hc hz
  · rintro ⟨hx,hy,hz⟩
    let a := (1+2*z.re)/3
    let b := (1+2*C u z)/3
    let c := (1+2*B u z)/3
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; linarith
    have hc : 0 ≤ c := by unfold c; linarith
    have hs := (convex_convexHull ℝ ({1,u,u^2} : Set ℂ)).sum_mem
      (t := Finset.univ) (w := ![a,b,c]) (z := ![(1:ℂ),u,u^2])
      (by intro i _; fin_cases i <;> simp [ha,hb,hc])
      (by simp only [Fin.sum_univ_three]; change a+b+c = 1; unfold a b c; linarith [h.total z])
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simp only [Fin.sum_univ_three] at hs
    have he : a • (1:ℂ) + b • u + c • u^2 = z := by
      apply h.same
      · simp only [add_re,smul_re,smul_eq_mul,one_re,h.real,h.square.real]
        unfold a b c
        linarith [h.total z]
      · have h₁ : C u u = 1 := by rw [C,← pow_succ,h.cube,one_re]
        have h₂ : C u (u^2) = -1/2 := by rw [C,← pow_add,h.fourth,h.real]
        simp only [C_add,C_smul,h.C_one,h₁,h₂]
        unfold a b c
        linarith [h.total z]
    rw [← he]
    exact hs

end Third
end Poly.TriSeven
