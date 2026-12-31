/- The marking argument adapts ../../heptagon5/formal/Hepta/CycleViews.lean
   to a cyclic group without assuming that n divides m.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.DirectSixKernelEquation
public import Poly.DirectSixRank
public import Poly.DirectSixHeight
public import Poly.DirectSixDirections

@[expose] public section

/-! Column weights and cyclic marks for six direct placements. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Complex Matrix Finset Function

open scoped Fin.NatCast

namespace Endpoint
variable {n m : ℕ}

theorem shifted [NeZero m] (i j : Fin m) (b : ℕ) :
    (i.val + b) % m = j.val ↔ i + (b:Fin m) = j := by
  rw [← Fin.val_inj, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]

theorem columns [NeZero m] (b : Fin 6 → ℕ) (t : Fin 6 → ℂ) (j : Fin m) :
    modThree (∑ i, directMatrix m (root m) b t i j) = 0 := by
  classical
  have h (k : Fin 6) : ∑ i : Fin m, (if i + (b k : Fin m) = j then (1:ZMod 3) else 0) = 1 :=
    (Equiv.sum_comp (Equiv.addRight (b k : Fin m))
      (fun i => if i = j then (1:ZMod 3) else 0)).trans (by simp)
  simp only [directMatrix,indexed,of_apply,map_sum,apply_ite modThree,map_zero,mod_three_X,
    shifted]
  rw [Finset.sum_comm]
  simp only [h,sum_const,card_univ,Fintype.card_fin]
  decide

theorem apply_matrix [NeZero m] (b : Fin 6 → ℕ) (t : Fin 6 → ℂ)
    (f : Fin m → Mass) (j : Fin m) :
    (directMatrix m (root m) b t *ᵥ f) j =
      ∑ i, X (root m ^ j.val * t i) * f (j + (b i:Fin m)) := by
  simp only [directMatrix,indexed,mulVec,dotProduct,of_apply,Finset.sum_mul,ite_mul,zero_mul,
    shifted]
  rw [Finset.sum_comm]
  simp

def yaw (m j : ℕ) : Circle := ⟨root m ^ j, by
  change root m ^ j ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right,Complex.norm_pow,root,cis_norm,one_pow]⟩

@[simp] theorem yaw_val (m j : ℕ) : (yaw m j : ℂ) = root m ^ j := rfl

theorem yaw_plus [NeZero m] (j : Fin m) (l : ℕ) :
    yaw m (j+(l:Fin m)).val = yaw m j.val * yaw m l := by
  apply Circle.ext
  simp only [yaw_val, Circle.coe_mul, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  rw [← pow_add,← reduce_power (root_primitive (NeZero.pos m)).pow_eq_one]

def posMark (n m : ℕ) (a : Circle) (i : Fin m) : Mass := hit n (yaw m i.val / a) 0
def negMark (n m : ℕ) (a : Circle) (i : Fin m) : Mass := hit n (-(yaw m i.val / a)) 0

private theorem mark_sum (hn : 0<n) (hm : 0<m) (a : Circle) (ha : (a:ℂ)^m = 1) :
    ∑ i, weight (posMark n m a i) = (n.gcd m : ℤ) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let d := n.gcd m
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hn
  let v (i : Fin m) := yaw m i.val / a
  have hv (i : Fin m) : (v i:ℂ)^m = 1 := by
    rw [show (v i:ℂ) = (yaw m i.val : ℂ) / (a : ℂ) from Circle.coe_div _ _,
      div_pow,ha,yaw_val,root_pow_n hm,div_one]
  have hi : Injective v := by
    intro i j e
    have ht := congrArg Subtype.val ((div_left_inj (a := a)).mp e)
    exact Fin.ext ((root_primitive hm).pow_inj i.isLt j.isLt ht)
  have hs : support (fun u : Circle => weight (hit d u 0)) ⊆ ↑(univ.image v) := by
    intro u hu
    have he : (u:ℂ)^d = 1 := by by_contra h; exact hu (by simp [hit,h])
    have hx := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr he).trans (Nat.gcd_dvd_right n m))
    have hy : ((u:ℂ) * a)^m = 1 := by rw [mul_pow,hx,ha,mul_one]
    obtain ⟨j,hj,hv⟩ := (root_primitive hm).eq_pow_of_pow_eq_one hy
    exact mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,div_eq_iff_eq_mul.mpr (Circle.ext hv)⟩
  have he := (hit_count hd (root_primitive hd) (fun _ => 0)).2
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hi.injOn] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  have hu : (v i:ℂ)^n = 1 ↔ (v i:ℂ)^d = 1 := by
    simp only [← orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h => Nat.dvd_gcd h (orderOf_dvd_iff_pow_eq_one.mpr (hv i)),
      fun h => h.trans (Nat.gcd_dvd_left n m)⟩
  change weight (hit n (v i) 0) = _
  simp only [hit, hu]

theorem marks (hn : 0<n) (hm : 0<m) (h3 : ¬3∣n) (a : ℕ) :
    modThree (∑ i, posMark n m (yaw m a) i) ≠ 0 := by
  have h := mark_sum hn hm (yaw m a) (root_pow_n hm a)
  rw [modThree,RingHom.comp_apply,map_sum,h,map_natCast]
  exact fun e => h3 (((ZMod.natCast_eq_zero_iff _ _).mp e).trans (Nat.gcd_dvd_left _ _))

end Endpoint
end Poly.DirectSix
