module
public import Hepta.Centroid
public import Hepta.TwoMoments

@[expose] public section
noncomputable section
namespace Hepta.WeightMoment
open Set Complex Function Finset Gr Rot
open scoped ComplexConjugate

/-- The zeroth and first translation equations in the two orientation layers. -/
def alpha (g : Placement) (b : Bool) : ℂ := swapConj b g.u

def value (g : Placement) (j : ℕ) (v : Bool → ℂ) (b : Bool) :=
  alpha g b ^ j * v (b ^^ g.rev)

def Valid (g : Fin 5 → Placement) (j : ℕ) :=
  ∃ v w : Bool → ℂ, (∀ b, (∑ i, value (g i) j v b) = 1) ∧
    ∀ b, ∑ i, (value (g i) (j+1) w b + swapConj b (g i).t * value (g i) j v b) = 0

variable {L : Layout 7} {g : Fin 5 → Placement}

theorem area (he : ∀ i z, (g i).atPt z = L.f i z) : Valid g 0 := by
  refine ⟨fun _ => 1/5,fun b => swapConj b L.centroid / 5,fun b => ?_, fun b => ?_⟩
  · norm_num [value]
  · have h := L.sum_centroid
    simp_rw [← he] at h
    cases b
    · apply Eq.trans _ (show (∑ i, (g i).atPt L.centroid)/5 = 0 by rw [h,zero_div])
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      cases hr : (g i).rev <;> simp [value,alpha,Placement.atPt,hr] <;> ring
    · apply Eq.trans _ (show conj (∑ i, (g i).atPt L.centroid)/5 = 0 by rw [h,map_zero,zero_div])
      rw [map_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      cases hr : (g i).rev <;> simp [value,alpha,Placement.atPt,hr] <;> ring

def wave (j : ℕ) (y : Circle) := (y:ℂ)⁻¹^j

def coeff (L : Layout 7) (n j : ℕ) (b : Bool) :=
  ∑ᶠ y : Circle, wave j y * U L n (b,y)

theorem shifted (a : Placement) (b : Bool) (j n : ℕ) :
    (∑ᶠ y : Circle, wave j y * U L n (a.perm (b,y))) =
      value a j (coeff L n j) b := by
  let d := swapInv b a.u
  have hd : (d:ℂ) = alpha a b := by
    cases b <;> simp [d,alpha,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)]
  have he (y : Circle) : a.perm (b,y) = (b ^^ a.rev,y*d) := by
    cases b <;> cases hr : a.rev <;> simp [Placement.perm,follow,Equiv.prodShear,hr,d]
  rw [← finsum_comp_equiv (Equiv.mulRight d⁻¹), value,coeff,mul_finsum]
  refine congrArg finsum (funext fun y => ?_)
  simp only [Equiv.coe_mulRight,he,inv_mul_cancel,mul_one,wave,Circle.coe_mul,
    Circle.coe_inv,mul_inv_rev,inv_inv,mul_pow,hd,mul_assoc]

theorem finite (a : Placement) (b : Bool) (k : ℕ) :
    HasFiniteSupport (fun y : Circle => U L k (a.perm (b,y))) :=
  HasFiniteSupport.comp_of_injective (g := fun y => a.perm (b,y))
    (fun _ _ h => congrArg Prod.snd (a.perm.injective h)) (finite_U L k)

theorem eval_first (hg : L.realizes g) (j : ℕ) (b : Bool) :
    (∑ i, value (g i) j (coeff L 1 j) b) = ∑ᶠ y : Circle, wave j y * rhs 1 y := by
  simp_rw [← shifted]
  rw [← finsum_sum_comm univ _ (fun i _ => (finite (L:=L) (g i) b 1).fun_mul_right _)]
  exact congrArg finsum (funext fun y => by
    rw [← mul_sum,← show rows g (U L 1) (b,y) = rhs 1 y from first_rows hg _]; rfl)

theorem eval_second (hg : L.realizes g) (j : ℕ) (b : Bool) :
    (∑ i, (value (g i) (j+1) (coeff L 2 (j+1)) b +
      (2 * swapConj b (g i).t) * value (g i) j (coeff L 1 j) b)) =
    ∑ᶠ y : Circle, wave (j+1) y * rhs 2 y := by
  simp_rw [← shifted,mul_finsum]
  have hf (i : Fin 5) :=
    (finite (L:=L) (g i) b 2).fun_mul_right (wave (j+1))
  have ht (i : Fin 5) := ((finite (L:=L) (g i) b 1).fun_mul_right (wave j)).fun_mul_right
    (fun _ => 2 * swapConj b (g i).t)
  simp_rw [← finsum_add_distrib (hf _) (ht _)]
  rw [← finsum_sum_comm univ _ (fun i _ => (hf i).fun_add (ht i))]
  refine congrArg finsum (funext fun y => ?_)
  rw [← show _ = rhs 2 y from second_rows hg (b,y),rows,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (g i).vec (b,y) = (y:ℂ) * swapConj b (g i).t := rfl
  rw [h,wave,wave,pow_succ]
  have hy := Circle.coe_ne_zero y
  field_simp

theorem rhs_first {j : ℕ} (h : 7 ∣ j) (ho : Odd j) :
    (∑ᶠ y : Circle, wave j y * rhs 1 y) = (root 7 - 1)*14 := by
  have he (y : Circle) : wave j y * chi y = chi y := by
    by_cases hy : y^7 = 1
    · have ha : (y:ℂ)^j = 1 := by
        obtain ⟨l,rfl⟩ := h
        rw [← Circle.coe_pow,pow_mul,hy,one_pow,Circle.coe_one]
      simp [wave,inv_pow,ha]
    · simp [chi_ite,hy]
  have ht (y : Circle) : wave j y * rhs 1 y =
      (root 7 - 1) * (chi y + chi (-y)) := by
    have hx := he (-y)
    have hn : wave j (-y) = -wave j y := by simp [wave,ho.neg_pow]
    rw [hn,neg_mul,neg_eq_iff_eq_neg] at hx
    unfold rhs
    rw [pow_one,pow_one,mul_left_comm, mul_add,he,← mul_assoc,mul_neg_one,
      neg_mul,hx,neg_neg]
  simp_rw [ht]
  rw [← mul_finsum,finsum_add_distrib chi_count.1 chi_neg_count.1,chi_count.2,chi_neg_count.2]
  norm_num

theorem rhs_second {j : ℕ} (h : 7 ∣ j) :
    (∑ᶠ y : Circle, wave (j+1) y * rhs 2 y) = 0 := by
  let s := ∑ᶠ y : Circle, wave (j+1) y * rhs 2 y
  have he : s = (root 7)⁻¹ * s := by
    unfold s
    rw [mul_finsum,← finsum_comp_equiv (Equiv.mulLeft r)]
    refine congrArg finsum (funext fun y => ?_)
    have hr := ((root_primitive (by decide : 0 < 7)).pow_eq_one_iff_dvd j).mpr h
    simp only [Equiv.coe_mulLeft,rhs_period,wave,Circle.coe_mul,mul_inv_rev,mul_pow,
      show (r:ℂ) = root 7 from rfl]
    rw [pow_succ (root 7)⁻¹,inv_pow (root 7),hr]
    ring
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,← he,sub_self] :
    (1-(root 7)⁻¹)*s = 0)).resolve_left
    (sub_ne_zero.mpr fun e => r_ne (sub_eq_zero.mpr (inv_eq_one.mp e.symm)))

theorem edge (hg : L.realizes g) {j : ℕ} (h : 7 ∣ j) (ho : Odd j) : Valid g j := by
  let c := (root 7-1)*14
  have hc : c ≠ 0 := mul_ne_zero r_ne (by norm_num)
  refine ⟨fun b => coeff L 1 j b / c,fun b => coeff L 2 (j+1) b / (2*c),?_,?_⟩
  · intro b
    have he : (∑ i, value (g i) j (coeff L 1 j) b) = c := (eval_first hg j b).trans (rhs_first h ho)
    apply Eq.trans _ ((congrArg (· / c) he).trans (div_self hc))
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  · intro b
    apply Eq.trans _ (show (∑ᶠ y : Circle, wave (j+1) y * rhs 2 y)/(2*c) = 0 by
      rw [rhs_second h,zero_div])
    rw [← eval_second hg j b,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [value]
    field_simp

end Hepta.WeightMoment

