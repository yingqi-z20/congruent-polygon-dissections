module
public import Hepta.Walk28

@[expose] public section
noncomputable section
namespace Hepta.Q28
open Finset Function

theorem rt_inj : Injective rt := by
  intro a b e
  exact ZMod.val_injective 7 (primitive.pow_inj a.val_lt b.val_lt e)

theorem rt_pow (a : E) (n : ℕ) : rt (n*a) = rt a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,rt_add,ih,pow_succ]

def wave (h : E) : (E → K) →ₗ[K] K where
  toFun f := ∑ t, f t * rt (h * (-t))
  map_add' _ _ := by simp [add_mul,sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum,mul_assoc]

theorem wave_shift (h k : E) (f : E → K) :
    wave h (fun t => f (t+k)) = rt (h*k) * wave h f := by
  change ∑ t, f (t+k) * rt (h * (-t)) = _ * ∑ t, f t * rt (h * (-t))
  rw [← Equiv.sum_comp (Equiv.addRight (-k)) (fun t => f (t+k)*rt (h*(-t))),mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [Equiv.coe_addRight,neg_add_cancel_right,neg_add,neg_neg,mul_add,rt_add]
  ac_rfl

theorem wave_separate (f : E → K) (h : ∀ j : Fin 7, wave j.val f = 0) : f = 0 := by
  let e := ZMod.finEquiv 7
  have hi : Injective (fun j => rt (-(e j))) :=
    rt_inj.comp ((neg_injective : Injective (Neg.neg : E → E)).comp e.injective)
  have hh : (fun i => f (e i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro j
    have ht := h j
    change ∑ t, f t * rt (j.val * (-t)) = 0 at ht
    simp_rw [rt_pow] at ht
    exact (e.toEquiv.sum_comp (fun t => f t * rt (-t)^j.val)).trans ht
  funext x
  obtain ⟨i,rfl⟩ := e.surjective x
  exact congrFun hh i

theorem wave_row (a b e f h k : E) (x y z : E → K)
    (he : ∀ t, x t + rt a * x (t+k) + rt b * x (t+3*k) + rt e * y t + rt f * z t = 0) :
    (1+rt (a+h*k)+rt (b+3*h*k))*wave h x + rt e*wave h y + rt f*wave h z = 0 := by
  have hh : x + rt a • (fun t => x (t+k)) + rt b • (fun t => x (t+3*k)) +
      rt e • y + rt f • z = (0:E → K) := funext he
  have hh' := congrArg (wave h) hh
  simp only [map_add,map_smul,map_zero,smul_eq_mul,wave_shift] at hh'
  rw [rt_add,rt_add,show 3*h*k=h*(3*k) by ring]
  linear_combination hh'

namespace Data
variable {p : Data} {x y : ℕ → E → K}

def Rows (p : Data) (x y : ℕ → E → K) :=
  x 4 = x 0 ∧ y 4 = y 0 ∧ ∀ (j : ℕ) (t : E),
    x j t + rt (proj p.a p.b j) * x j (t+1) + rt (proj p.c p.d j) * x j (t+3) +
      rt (proj p.e 0 j) * y j t + rt (proj p.f p.f j) * y (j+1) t = 0 ∧
    y (j+1) t + rt (proj p.a (-p.b) (j+1)) * y (j+1) (t-1) +
      rt (proj p.c (-p.d) (j+1)) * y (j+1) (t-3) +
      rt (proj p.e 0 (j+1)) * x (j+1) t + rt (proj p.f p.f j) * x j t = 0

theorem Rows.walk (hxy : p.Rows x y) (h : E) :
    p.Walk h (fun j => wave h (x j)) (fun j => wave h (y j)) := by
  refine ⟨congrArg _ hxy.1,congrArg _ hxy.2.1,fun j => ⟨?_,?_⟩⟩
  · simpa only [mul_one] using wave_row (proj p.a p.b j) (proj p.c p.d j) (proj p.e 0 j)
      (proj p.f p.f j) h 1 (x j) (y j) (y (j+1)) (fun t => by
        rw [mul_one]; exact (hxy.2.2 j t).1)
  · simpa only [mul_neg_one,sub_eq_add_neg] using wave_row (proj p.a (-p.b) (j+1))
      (proj p.c (-p.d) (j+1)) (proj p.e 0 (j+1)) (proj p.f p.f j) h (-1)
      (y (j+1)) (x (j+1)) (x j) (fun t => by
        rw [mul_neg_one,← sub_eq_add_neg,← sub_eq_add_neg]; exact (hxy.2.2 j t).2)

theorem Rows.zero (hxy : p.Rows x y)
    (h : ∀ i ∈ p.risks, wave i.val (x 0) = 0 ∧ wave i.val (y 0) = 0) :
    ∀ j, x j = 0 ∧ y j = 0 := by
  intro j
  have hh (i : Fin 7) : wave i.val (x j) = 0 ∧ wave i.val (y j) = 0 :=
    (hxy.walk i.val).zero (fun e => h i (mem_filter.mpr ⟨mem_univ _,e⟩)) j
  exact ⟨wave_separate _ (fun i => (hh i).1),wave_separate _ (fun i => (hh i).2)⟩

/-- Only surjectivity of the parametrization is needed. -/
theorem upper {I : Type*} [Fintype I] (M : Matrix I I K) (ι : Bool → ℕ → E → I)
    (hs : ∀ i, ∃ b j t, ι b j t = i) (hp : p.Nonzero)
    (hr : ∀ f, M.mulVec f = 0 → p.Rows (fun j t => f (ι false j t)) (fun j t => f (ι true j t))) :
    nullity M ≤ 6 := by
  let S := LinearMap.ker M.mulVecLin
  let L : (Bool × ↥p.risks) → ((I → K) →ₗ[K] K) :=
    fun v => (wave v.2.val.val).comp (LinearMap.pi (fun t => LinearMap.proj (ι v.1 0 t)))
  let u := (LinearMap.pi L).comp S.subtype
  have hu : Injective u := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f he
    have hx := (hr f.val f.property).zero (fun i hi =>
      ⟨congrFun he (false,⟨i,hi⟩),congrFun he (true,⟨i,hi⟩)⟩)
    apply Subtype.ext
    funext i
    obtain ⟨b,j,t,rfl⟩ := hs i
    cases b
    · exact congrFun (hx j).1 t
    · exact congrFun (hx j).2 t
  have h := LinearMap.finrank_le_finrank_of_injective hu
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at h
  exact h.trans (Nat.mul_le_mul_left 2 (p.risks_le hp))

end Data
end Hepta.Q28

