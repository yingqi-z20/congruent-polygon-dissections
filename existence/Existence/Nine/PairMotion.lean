module

public import Existence.Nine.Defs
public import Existence.Nine.PairExit

/-! The three placements of W and the rotation used to bypass the hole.
All translations, including those after several steps, lie in Γ. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Pair
open Complex DihedralGroup Function Poly.Winding Rounding

theorem one_in_lattice : (1 : ℂ) ∈ Γ := by
  have h := Z6.eval_of_beq (x := Z6.sub (Z6.add
      (Z6.smul 2 (Z6.sub (Z6.rot 8 Table.Vz) (Z6.rot 1 Table.Vz)))
      (Z6.rot 3 Table.Vz)) (Z6.rot 6 Table.Vz))
      (y := Z6.smul 18 Z6.one) (by decide +kernel)
  simp only [Z6.eval_sub,Z6.eval_add,Z6.eval_smul,Z6.eval_rot,Z6.eval_one] at h
  have he : 1 = (vv * U ^ 8 - vv * U ^ 1) + (vv * U ^ 8 - vv * U ^ 1)
      + vv * U ^ 3 - vv * U ^ 6 := by
    unfold vv
    norm_num at h
    linear_combination -h / 18
  rw [he]
  exact Γ.sub_mem (Γ.add_mem (Γ.add_mem (Γ.sub_mem (mem_gen _ _ 8) (mem_gen _ _ 1))
    (Γ.sub_mem (mem_gen _ _ 8) (mem_gen _ _ 1))) (mem_gen _ _ 3)) (mem_gen _ _ 6)

theorem sum_in_lattice : 1 + U ∈ Γ :=
  Γ.add_mem one_in_lattice (by
    simpa only [pow_one,mul_one] using Existence.mul_mem (by decide) U_prim one_in_lattice 1)

/-- The reflection fixing the bisector of the sector. -/
def mirror : H := sr (-1)

theorem mirror_apply (x : ℂ) : gf mirror x = U * (starRingEnd ℂ) x := by
  rw [mirror,gf,neg_neg,show (1 : ZMod 9).val = 1 by decide,pow_one]

def initRot (s : ZMod 3) : H := if s = 2 then mirror else 1

def seed (s : ZMod 3) (x : ℂ) : ℂ :=
  gf (initRot s) x + if s = 0 then 0 else 1

def T (x : ℂ) : ℂ := U ^ 5 * x + (1 + U)

theorem T_injective : Injective T := fun _ _ h =>
  mul_left_cancel₀ (pow_ne_zero _ U_ne_zero) (add_right_cancel h)

theorem T_period (x : ℂ) : T^[9] x = x := by
  have hu : U ^ 5 - 1 ≠ 0 := sub_ne_zero.mpr
    (U_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have aux (n : ℕ) :
      (U ^ 5 - 1) * T^[n] x + (1+U) = (U ^ 5) ^ n * ((U ^ 5 - 1) * x + (1+U)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',T,pow_succ]
      linear_combination (U^5) * ih
  have h := aux 9
  rw [← pow_mul, Nat.mul_comm 5 9, pow_mul, U_pow_nine, one_pow, one_mul] at h
  exact mul_left_cancel₀ hu (add_right_cancel h)

def start (j : ZMod 3 × Fin 9) (x : ℂ) := T^[j.2.val] (seed j.1 x)

def turn (j : ZMod 3 × Fin 9) : H := r 5 ^ j.2.val * initRot j.1

theorem rot_five (x : ℂ) : gf (r 5) x = U ^ 5 * x := by
  rw [gf,show (5 : ZMod 9).val = 5 by decide]

theorem start_eq (j : ZMod 3 × Fin 9) (x : ℂ) : start j x = gf (turn j) x + start j 0 := by
  unfold start turn
  generalize j.2.val = n
  induction n with
  | zero =>
    rw [pow_zero,one_mul,iterate_zero_apply,iterate_zero_apply,seed,seed,
      ← g_apply _ 0,map_zero,zero_add]
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',T,T,ih,pow_succ' (r (5 : ZMod 9)) n,mul_assoc (r (5 : ZMod 9)),gf_mul (r 5),
      rot_five,mul_add,add_assoc]

def offset (j : ZMod 3 × Fin 9) : Γ := ⟨start j 0,by
  unfold start
  generalize j.2.val = n
  induction n with
  | zero =>
    rw [iterate_zero_apply,seed,← g_apply _ 0,map_zero,zero_add]
    split
    · exact Γ.zero_mem
    · exact one_in_lattice
  | succ n ih =>
    rw [iterate_succ_apply',T]
    exact Γ.add_mem (Existence.mul_mem (by decide) U_prim ih 5) sum_in_lattice⟩

def back (j : ZMod 3 × Fin 9) (y : ℂ) : ℂ :=
  gf (turn j)⁻¹ (y - (offset j : ℂ))

theorem back_start (j : ZMod 3 × Fin 9) (x : ℂ) : back j (start j x) = x := by
  rw [back,start_eq,offset]
  simp only [add_sub_cancel_right,gf_inv]

theorem start_back (j : ZMod 3 × Fin 9) (x : ℂ) : start j (back j x) = x := by
  rw [start_eq,back,gf_inv',offset]
  exact sub_add_cancel _ _

/-- Representative source cells split by the first time of exit. -/
def cell (j : ZMod 3 × Fin 9) : Set ℂ :=
  {x | x ∈ Wt ∧ Exit T Wminus j.2.val (seed j.1 x)}

private theorem exit_pw (n : ℕ) :
    Piecewise Set.univ (fun x => Exit T Wminus n x) := by
  have p : Piecewise Set.univ (fun x => x ∈ Wminus) :=
    pw_hull (Set.finite_singleton _ |>.insert _ |>.insert _)
  have q (k : ℕ) : Piecewise Set.univ (fun x => T^[k] x ∈ Wminus) := by
    induction k with
    | zero => exact p
    | succ k ih =>
      exact ih.comp_affine ((LinearMap.mulLeft ℝ (U^5)).toAffineMap +
        AffineMap.const ℝ ℂ (1+U)) (fun _ _ => Set.mem_univ _)
  have a : Piecewise Set.univ (fun x => ∀ k, k < n → T^[k] x ∈ Wminus) := by
    have h := pw_pi (g := fun k : Fin n => fun x => T^[k.val] x ∈ Wminus) (fun k => q k.val)
    obtain ⟨s,hs⟩ := h
    refine ⟨s,fun x hx y hy e => ?_⟩
    have eq (k : ℕ) (hk : k < n) : (T^[k] x ∈ Wminus) = (T^[k] y ∈ Wminus) :=
      congrFun (hs x hx y hy e) ⟨k,hk⟩
    exact propext ⟨fun hx k hk => (eq k hk).mp (hx k hk),
      fun hy k hk => (eq k hk).mpr (hy k hk)⟩
  exact pw_and a ((q n).map Not)

theorem cell_pw (j : ZMod 3 × Fin 9) : Piecewise D (fun x => x ∈ cell j) := by
  have p : Piecewise D (fun x => x ∈ Wt) :=
    pw_hull (Set.finite_singleton _ |>.insert _ |>.insert _)
  refine pw_and p ?_
  unfold seed
  simp_rw [← g_apply]
  exact (exit_pw _).comp_affine
    ((g (initRot j.1)).toLinearEquiv.toLinearMap.toAffineMap +
      AffineMap.const ℝ ℂ (if j.1 = 0 then 0 else 1)) (fun _ _ => Set.mem_univ _)

end Existence.Nine.Pair
