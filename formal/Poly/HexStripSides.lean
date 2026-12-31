module

public import Poly.HexStripFlux

@[expose] public section

/-! The n directions in a regular 2n-gon and the lifted coordinates
at all its vertices. The origin of each coordinate is the vertex 1. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set Complex

variable {n : ℕ} {ι : Type*}

def edge (i : Fin n) : ℂ := dir (2*n) (root (2*n) ^ i.val)
def sideLength (n : ℕ) : ℝ := ‖root (2*n) - 1‖

theorem sideLength_pos (hn : 3 ≤ n) : 0 < sideLength n := by
  have hp := root_primitive (show 0 < 2*n by omega)
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne_one (by omega)))

theorem half_turn (hn : 3 ≤ n) : root (2*n) ^ n = -1 := by
  have hp := root_primitive (show 0 < 2*n by omega)
  have h : (root (2*n) ^ n) ^ 2 = 1 := by rw [← pow_mul,mul_comm n 2,hp.pow_eq_one]
  refine (sq_eq_one_iff.mp h).resolve_left (fun e => ?_)
  have h' := hp.pow_inj (i := n) (j := 0) (by omega) (by omega) (by rw [pow_zero,e])
  omega

theorem root_vertex (hn : 3 ≤ n) (m : ℕ) : root (2*n)^m ∈ crown (2*n) 1 := by
  change (root (2*n)^m)^(2*n) = 1^(2*n)
  rw [root_pow_n (by omega),one_pow]

theorem edge_norm (hn : 3 ≤ n) (i : Fin n) : ‖edge i‖ = sideLength n := by
  rw [edge,dir,norm_mul,crown_unit (by omega) norm_one (root_vertex hn _),one_mul,sideLength]

theorem edge_ne (hn : 3 ≤ n) (i : Fin n) : edge i ≠ 0 :=
  norm_pos_iff.mp ((edge_norm hn i).symm ▸ sideLength_pos hn)

theorem edge_height_pos (hn : 3 ≤ n) {i j : Fin n} (h : i < j) :
    0 < height (edge i) (edge j) := by
  have hp := root_primitive (show 0 < 2*n by omega)
  have hs := (step_bounds (show 5 ≤ 2*n by omega)).1
  have k : 0 < j.val - i.val := by omega
  have hlt : (j.val - i.val : ℕ) < n := by omega
  have e : (n:ℝ) * step (2*n) = Real.pi := by
    have h' : ((2*n:ℕ):ℝ) * step (2*n) = 2 * Real.pi :=
      mul_div_cancel₀ _ (by exact_mod_cast (show 2*n ≠ 0 by omega))
    push_cast at h'
    linarith
  change 0 < (edge j / edge i).im
  rw [edge,edge,dir,dir,mul_div_mul_right _ _ (sub_ne_zero.mpr (hp.ne_one (by omega))),
    div_eq_mul_inv,← pow_sub₀ _ (hp.ne_zero (by omega)) (Fin.lt_def.mp h).le,root_pow,
    cis,exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast k) hs)
    ((mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hs).trans_eq e)

theorem edge_height_neg (hn : 3 ≤ n) {i j : Fin n} (h : j < i) :
    height (edge i) (edge j) < 0 := swap_div (edge_height_pos hn h)

theorem edge_height_eq (hn : 3 ≤ n) (i j : Fin n) :
    height (edge i) (edge j) = 0 ↔ i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact iff_of_false (edge_height_pos hn h).ne' h.ne
  · subst j; exact iff_of_true (height_self _) rfl
  · exact iff_of_false (edge_height_neg hn h).ne h.ne'

theorem delta_edge (hn : 3 ≤ n) (i j : Fin n) :
    delta (edge i) (edge j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j; simp only [delta_self (edge_ne hn i),↓reduceIte]
  simp only [delta,edge_height_eq hn,h,↓reduceIte]

namespace Paving
variable (T : Paving (2*n) ι) [Fintype ι]

theorem axis_exists (hn : 3 ≤ n) (t : ι) {d : ℂ} (ht : d = T.u t ∨ d = T.v t) :
    ∃ i : Fin n, height (edge i) d = 0 := by
  obtain ⟨x,hx,h⟩ := T.aligned (by omega) t ht
  have he : x^(2*n) = 1 := (show x^(2*n) = 1^(2*n) from hx).trans (one_pow _)
  have : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨m,hm,rfl⟩ := (root_primitive (by omega : 0 < 2*n)).eq_pow_of_pow_eq_one he
  by_cases hmn : m < n
  · exact ⟨⟨m,hmn⟩,h⟩
  refine ⟨⟨m-n,by omega⟩,?_⟩
  have eq : root (2*n)^m = -(root (2*n)^(m-n)) := by
    calc
      _ = root (2*n)^(m-n+n) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_add,half_turn hn,mul_neg_one]
  rw [eq,dir,neg_mul,height_neg,neg_eq_zero] at h
  exact h

def coord (hn : 3 ≤ n) (i : Fin n) : T.Coord (edge i) := T.coordinate (by omega) (edge i)

namespace Coord
variable {T} {i : Fin n} (X : T.Coord (edge i))

private theorem incr (hn : 3 ≤ n) {x : ℂ} (hx : x ∈ crown (2*n) 1) :
    X.F (x * root (2*n)) = X.F x + delta (edge i) (dir (2*n) x) := by
  have he := X.outer (subset_convexHull ℝ _ hx)
    (by rw [add_dir]; exact subset_convexHull ℝ _ (next_mem hx (by omega)))
    (dir_ne (by omega) (crown_ne hx (by omega) one_ne_zero))
    (side_low (by omega) one_ne_zero hx)
  rw [add_dir] at he
  linarith

/-- Each coordinate increases on precisely its own edge in the first half. -/
theorem vertex (hn : 3 ≤ n) (m : ℕ) (hm : m ≤ n) :
    X.F (root (2*n)^m) = if i.val < m then 1 else 0 := by
  induction m with
  | zero => simp [X.start]
  | succ m ih =>
    have hm' : m < n := by omega
    rw [pow_succ,X.incr hn (root_vertex hn m),ih hm'.le,
      show dir (2*n) (root (2*n)^m) = edge (⟨m,hm'⟩ : Fin n) from rfl,delta_edge hn]
    simp only [Fin.ext_iff]
    split_ifs <;> norm_num <;> omega

/-- On the opposite half the coordinate decreases in exactly the same place. -/
theorem opposite (hn : 3 ≤ n) (m : ℕ) (hm : m ≤ n) :
    X.F (-(root (2*n)^m)) = if i.val < m then 0 else 1 := by
  induction m with
  | zero =>
    have h := X.vertex hn n le_rfl
    rw [half_turn hn,ite_eq_left i.isLt] at h
    simpa using h
  | succ m ih =>
    have hm' : m < n := by omega
    have hx : -(root (2*n)^m) ∈ crown (2*n) 1 := by
      change (-(root (2*n)^m))^(2*n) = 1^(2*n)
      rw [(even_two_mul n).neg_pow]
      exact root_vertex hn m
    rw [pow_succ,← neg_mul,X.incr hn hx,ih hm'.le,
      show dir (2*n) (-(root (2*n)^m)) = -edge (⟨m,hm'⟩ : Fin n) by rw [dir,neg_mul]; rfl,
      delta_neg,delta_edge hn]
    simp only [Fin.ext_iff]
    split_ifs <;> norm_num <;> omega

end Coord
end Paving
end Poly.HexStrip
