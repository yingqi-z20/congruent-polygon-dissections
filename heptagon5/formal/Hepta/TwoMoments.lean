module
public import Hepta.System

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Function Finset Rot

/-! The two moment equations on both orientation layers, including the
odd homogeneous solution obtained if the first moment is not periodic. -/

def U (L : Layout 7) (n : ℕ) (v : View) := M n (L.boundary 0 v)
def rot (v : View) : View := (v.1,r*v.2)
def variation (L : Layout 7) (v : View) := U L 1 (rot v) - U L 1 v
def adjusted (L : Layout 7) (v : View) := root 7 * U L 2 v - U L 2 (rot v)

theorem rot_injective : Injective rot := by
  intro v w h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (mul_left_cancel (show r*v.2 = r*w.2 from h₂))

theorem rot_perm (a : Placement) (v : View) : a.perm (rot v) = rot (a.perm v) := by
  rcases a with ⟨_|_,u,t⟩ <;> rcases v with ⟨_|_,y⟩ <;>
    simp [rot,Placement.perm,follow,Equiv.prodShear,mul_assoc]

theorem rot_vec (a : Placement) (v : View) : a.vec (rot v) = root 7 * a.vec v := by
  simp only [rot,Placement.vec,vect,Circle.coe_mul,show (r:ℂ) = root 7 from rfl,mul_assoc]
  rfl

variable {L : Layout 7} {g : Fin 5 → Placement}

theorem finite_U (L : Layout 7) (k : ℕ) : HasFiniteSupport (U L k) :=
  (L.shape.finite_views (rayDir_ne (by decide : 5 ≤ 7) 0)).comp (g := M k) (map_zero _)

theorem finite_variation (L) : HasFiniteSupport (variation L) :=
  (HasFiniteSupport.comp_of_injective (f := U L 1) (g := rot) rot_injective
    (finite_U L 1)).fun_sub (finite_U L 1)

theorem finite_adjusted (L) : HasFiniteSupport (adjusted L) :=
  ((finite_U L 2).fun_mul_right (fun _ => root 7)).fun_sub
    (HasFiniteSupport.comp_of_injective (f := U L 2) (g := rot) rot_injective (finite_U L 2))

theorem odd_U (L) (b : Bool) (y : Circle) : U L 1 (b,-y) = -U L 1 (b,y) := by
  cases b
  · exact odd_A L.shape y
  · exact odd_A L.shape.flipped y

theorem odd_variation (L) (b : Bool) (y : Circle) :
    variation L (b,-y) = -variation L (b,y) := by
  simp only [variation,rot,mul_neg,odd_U]
  abel

theorem boundary_rows (hg : L.realizes g) (v : View) (k : ℕ) :
    ∑ i, M k (X ((g i).vec v) * L.boundary 0 ((g i).perm v)) = rhs k v.2 := by
  have he := congrArg (M k) (L.equation hg 0 v)
  simp only [act,map_sum,map_add,← Circle.coe_neg,M_times_hit,edge,opp,map_sub,M_X] at he
  rw [he]
  unfold rhs
  simp only [zero_add,pow_zero,pow_one,one_pow]
  rw [neg_pow (root 7)]
  ring

theorem first_rows (hg : L.realizes g) (v : View) : rows g (U L 1) v = rhs 1 v.2 := by
  rw [← boundary_rows hg]
  exact sum_congr rfl fun i _ => (M_one_move (M_tips_zero (L.shape.viewed _) (rayDir_ne (by decide) _)) _).symm

theorem second_rows (hg : L.realizes g) (v : View) :
    rows g (U L 2) v + ∑ i, 2 * (g i).vec v * U L 1 ((g i).perm v) = rhs 2 v.2 := by
  rw [← boundary_rows hg,rows,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (M_two_move (M_tips_zero (L.shape.viewed _) (rayDir_ne (by decide) _)) _).symm

theorem variation_rows (hg : L.realizes g) (v : View) : rows g (variation L) v = 0 := by
  have h : rows g (variation L) v = rows g (U L 1) (rot v) - rows g (U L 1) v := by
    simp [rows,variation,rot_perm,sum_sub_distrib]
  rw [h,first_rows hg,first_rows hg]
  exact sub_eq_zero.mpr (rhs_period 1 _)

theorem adjusted_rows (hg : L.realizes g) (hh : variation L = 0) (v : View) :
    rows g (adjusted L) v = (root 7 - 1)*(root 7 ^ 2 - 1)*(chi v.2 + 1 * chi (-v.2)) := by
  have he (w) : U L 1 (rot w) = U L 1 w := sub_eq_zero.mp (congrFun hh w)
  have he' (i) : 2 * (g i).vec (rot v) * U L 1 ((g i).perm (rot v)) =
      root 7 * (2 * (g i).vec v * U L 1 ((g i).perm v)) := by
    rw [rot_vec,rot_perm,he]
    ring
  have hs := second_rows hg (rot v)
  simp_rw [he',← mul_sum,show (rot v).2 = r*v.2 from rfl,rhs_period] at hs
  have hd : rows g (adjusted L) v = root 7 * rows g (U L 2) v - rows g (U L 2) (rot v) := by
    simp [rows,adjusted,mul_sum,rot_perm,sum_sub_distrib]
  rw [hd,mul_assoc (root 7 - 1),← rhs_two]
  linear_combination root 7 * second_rows hg v - hs

end Hepta.Gr
