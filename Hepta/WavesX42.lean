module
public import Hepta.WalkX42

@[expose] public section
noncomputable section
namespace Hepta.X42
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

theorem wave_row (a b c h k : E) (x l y z : E → K)
    (he : ∀ t, x t + l (t+k) + rt a * l (t-k) + rt b * y t + rt c * z (t+3*k) = 0) :
    wave h x + (rt (h*k)+rt (a-h*k))*wave h l +
      rt b*wave h y + rt (c+3*h*k)*wave h z = 0 := by
  have hh : x + (fun t => l (t+k)) + rt a • (fun t => l (t+(-k))) +
      rt b • y + rt c • (fun t => z (t+3*k)) = (0:E → K) := by
    simp_rw [sub_eq_add_neg] at he
    exact funext he
  have hh' := congrArg (wave h) hh
  simp only [map_add,map_smul,map_zero,smul_eq_mul,wave_shift] at hh'
  rw [show a-h*k = a+h*(-k) by ring,rt_add,rt_add,show 3*h*k=h*(3*k) by ring]
  linear_combination hh'

def Rows (w : Six E) (p q : E) (x y : ℕ → E → K) :=
  (∀ j, x (j+6) = x j) ∧ (∀ j, y (j+6) = y j) ∧ ∀ (j : ℕ) (t : E),
    x j t + x (j+1) (t+1) + rt (proj p q j w.a w.b) * x (j+1) (t-1) +
      rt (proj p q j w.c w.d) * y j t + rt (proj p q j w.e w.f) * y (j+3) (t+3) = 0 ∧
    y j t + y (j+5) (t-1) + rt (proj p q j w.b w.a) * y (j+5) (t+1) +
      rt (proj p q j w.d w.c) * x j t + rt (proj p q j w.f w.e) * x (j+3) (t-3) = 0

variable {w : Six E} {p q : E} {x y : ℕ → E → K}

theorem Rows.walk (u : Rows w p q x y) (h : E) :
    Walk w p q h (fun j => wave h (x j)) (fun j => wave h (y j)) := by
  refine ⟨fun j => congrArg _ (u.1 j),fun j => congrArg _ (u.2.1 j),fun j => ⟨?_,?_⟩⟩
  · simpa only [line,mul_one] using wave_row (proj p q j w.a w.b) (proj p q j w.c w.d)
      (proj p q j w.e w.f) h 1 (x j) (x (j+1)) (y j) (y (j+3)) (fun t => by
        rw [mul_one]; exact (u.2.2 j t).1)
  · simpa only [line,mul_neg_one,sub_eq_add_neg,neg_neg] using
      wave_row (proj p q j w.b w.a) (proj p q j w.d w.c)
      (proj p q j w.f w.e) h (-1) (y j) (y (j+5)) (x j) (x (j+3)) (fun t => by
        rw [mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg,← sub_eq_add_neg]; exact (u.2.2 j t).2)

theorem Rows.zero (u : Rows w p q x y) (hg : good w p q)
    (he : ∀ i : Fin 7, wave i.val (y 2) - 4*wave i.val (x 0) - 5*wave i.val (x 3) -
      6*wave i.val (y 5) = 0) : ∀ j, x j = 0 ∧ y j = 0 := by
  intro j
  have hh (i : Fin 7) : wave i.val (x j) = 0 ∧ wave i.val (y j) = 0 :=
    (u.walk i.val).zero hg (he i) j
  exact ⟨wave_separate _ (fun i => (hh i).1),wave_separate _ (fun i => (hh i).2)⟩

theorem upper {I : Type*} [Fintype I] (M : Matrix I I K) (ι : Bool → ℕ → E → I)
    (hs : ∀ i, ∃ b j t, ι b j t = i) (hg : good w p q)
    (hr : ∀ f, M.mulVec f = 0 → Rows w p q (fun j t => f (ι false j t))
      (fun j t => f (ι true j t))) : nullity M ≤ 7 := by
  let S := LinearMap.ker M.mulVecLin
  let A : Fin 7 → Bool → ℕ → ((I → K) →ₗ[K] K) := fun (i : Fin 7) b j =>
    (wave i.val).comp (LinearMap.pi (fun t => LinearMap.proj (ι b j t)))
  let L : Fin 7 → ((I → K) →ₗ[K] K) :=
    fun i => A i true 2 - (4:K) • A i false 0 - (5:K) • A i false 3 - (6:K) • A i true 5
  let u := (LinearMap.pi L).comp S.subtype
  have hu : Injective u := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f he
    have hx := (hr f.val f.property).zero hg (fun i => congrFun he i)
    apply Subtype.ext
    funext i
    obtain ⟨b,j,t,rfl⟩ := hs i
    cases b
    · exact congrFun (hx j).1 t
    · exact congrFun (hx j).2 t
  have h := LinearMap.finrank_le_finrank_of_injective hu
  rw [Module.finrank_pi,Fintype.card_fin] at h
  exact h

end Hepta.X42
