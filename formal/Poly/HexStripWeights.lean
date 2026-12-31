module

public import Poly.HexStripSides

@[expose] public section

/-! Separable weights in a pair of lifted coordinates. Each boundary
contributes exactly the product of the two endpoint increments. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set Complex Function

variable {n : ℕ} {ι : Type*}

/-- The sign convention at zero is immaterial, since the increment then vanishes. -/
def polarity (a : ℝ) : ℝ := if 0 < a then 1 else -1

theorem polarity_ne (a : ℝ) : polarity a ≠ 0 := by unfold polarity; split <;> norm_num

theorem polarity_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    polarity (a*b) = polarity a * polarity b := by
  unfold polarity
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb
  · rw [ite_eq_left (mul_pos_of_neg_of_neg ha hb),ite_eq_right ha.not_gt,ite_eq_right hb.not_gt]
    norm_num
  · rw [ite_eq_right (mul_neg_of_neg_of_pos ha hb).not_gt,ite_eq_right ha.not_gt,ite_eq_left hb,mul_one]
  · rw [ite_eq_right (mul_neg_of_pos_of_neg ha hb).not_gt,ite_eq_left ha,ite_eq_right hb.not_gt,one_mul]
  · rw [ite_eq_left (mul_pos ha hb),ite_eq_left ha,ite_eq_left hb,one_mul]

theorem polarity_div {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    polarity (a/b) = polarity a * polarity b := by
  rw [div_eq_mul_inv,polarity_mul ha (inv_ne_zero hb)]
  simp [polarity]

/-- Difference between the values at the right and left endpoints of
the interval with endpoints x and x+a. -/
def inc (F : ℝ → ℝ) (x a : ℝ) : ℝ := polarity a * (F (x+a) - F x)

@[simp] theorem inc_id (x a : ℝ) : inc id x a = |a| := by
  simp only [inc,polarity,id_eq,add_sub_cancel_left]
  split
  · rename_i h; rw [one_mul,abs_of_pos h]
  · rename_i h; rw [neg_one_mul,abs_of_nonpos (le_of_not_gt h)]

theorem inc_endpoints (F : ℝ → ℝ) (x a : ℝ) :
    inc F x a = F (max x (x+a)) - F (min x (x+a)) := by
  unfold inc polarity
  split
  · rename_i h
    rw [one_mul,max_eq_right (by linarith),min_eq_left (by linarith)]
  · rename_i h
    rw [neg_one_mul,neg_sub,max_eq_left (by linarith),min_eq_right (by linarith)]

theorem polarity_height (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    polarity (height (a • edge i) (b • edge j)) =
      polarity (height (edge i) (edge j)) * polarity a * polarity b := by
  have hh := mt (edge_height_eq hn i j).mp hij
  rw [height_scale_axis,map_smul,smul_eq_mul,polarity_div (mul_ne_zero hb hh) ha,
    polarity_mul hb hh]
  ring

namespace Paving
variable (T : Paving (2*n) ι)

include T in
theorem flux_sides (hn : 3 ≤ n) (i : Fin n) (W : ℂ → ℝ) :
    flux (frame (2*n) 1) (edge i) W =
      (W (root (2*n)^(i.val+1)) - W (root (2*n)^i.val)) +
      (W (-(root (2*n)^(i.val+1))) - W (-(root (2*n)^i.val))) := by
  have hs (x : ℂ) : HasFiniteSupport (fun z => bit (z = x) • W z) := by
    apply (finite_singleton x).subset
    intro z hz
    exact show z = x from by_contra fun hn => hz (by simp [bit_false hn])
  have h (x : ℂ) : (∑ᶠ z, bit (z = x) • W z) = W x := by
    rw [finsum_eq_single _ x (fun _ hn => by simp [bit_false hn]), bit_true rfl, one_smul]
  let a := root (2*n)^i.val
  have ha : a^(2*n) = 1 := root_pow_n (by omega) i.val
  have hu : ‖a‖ = 1 := norm_eq_one_of_pow_eq_one ha (by omega)
  have hu' : ‖-a‖ = 1 := by rw [norm_neg,hu]
  have he : -edge i = dir (2*n) (-a) := by rw [dir,neg_mul]; rfl
  have h5 : 5 ≤ 2*n := by omega
  have hb := T.body (by omega)
  simp only [flux,tip_body hb _ (edge_ne hn i),he]
  simp only [show edge i = dir (2*n) a from rfl,
    frame_bottom h5 norm_one hu, frame_bottom h5 norm_one hu',
    (even_two_mul n).neg_pow,ha,one_pow,↓reduceIte,add_smul,sub_smul]
  rw [finsum_add_distrib ((hs _).fun_sub (hs _)) ((hs _).fun_sub (hs _)),
    finsum_sub_distrib (hs _) (hs _),finsum_sub_distrib (hs _) (hs _),h,h,h,h,neg_mul,pow_succ]

variable [Fintype ι]

def test (hn : 3 ≤ n) (i j : Fin n) (F G : ℝ → ℝ) (z : ℂ) : ℝ :=
  F ((T.coord hn i).F z) * G ((T.coord hn j).F z)

/-- The two outer sides project to the two parallel sides of a unit square.
The orientation depends only on the order of the two axes. -/
theorem flux_outer (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (F G : ℝ → ℝ) :
    flux (frame (2*n) 1) (edge i) (T.test hn i j F G) =
      -polarity (height (edge i) (edge j)) * ((F 1 - F 0) * (G 1 - G 0)) := by
  rw [T.flux_sides hn]
  have hi : i.val + 1 ≤ n := i.isLt
  simp only [test,Coord.vertex _ hn _ hi, Coord.vertex _ hn _ i.isLt.le,
    Coord.opposite _ hn _ hi,Coord.opposite _ hn _ i.isLt.le,
    Nat.lt_succ_self,lt_self_iff_false,↓reduceIte,polarity]
  rcases lt_or_gt_of_ne hij with h|h
  · simp only [ite_eq_left (edge_height_pos hn h),ite_eq_right (show ¬ j.val < i.val+1 by omega),
      ite_eq_right (show ¬ j.val < i.val by omega)]
    ring
  · simp only [ite_eq_right (edge_height_neg hn h).not_gt,ite_eq_left (show j.val < i.val+1 by omega),
      ite_eq_left (show j.val < i.val by omega)]
    ring

end Paving
end Poly.HexStrip
