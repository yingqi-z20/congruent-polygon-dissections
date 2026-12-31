module

public import Poly.CommonGapNear
public import Poly.FiveCornersCount

@[expose] public section

/-! Angle coordinates for the five-placement obstruction. One unit of
index is half a vertex spacing. For a negative rotation centre we reverse
every radius by changing the parity of the vertex indices. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex TwoCenters.Gap
open scoped ComplexConjugate Real
variable {n : ℕ} {p x : ℤ} {u : ℂ}

def sigma (p : ℤ) : ℝ := if p = 0 then 1 else -1
def alpha (n : ℕ) : ℝ := 2*theta n
def rot (n : ℕ) (x : ℤ) := cis (x*alpha n)
def node (n : ℕ) (p x : ℤ) : ℂ := sigma p * rot n x
def coeff (k : ℤ) := cis (k*π/3)
def spin (t : ℝ) (k : ℤ) (z : ℂ) := (t:ℂ) + coeff k * (z-t)
def reflect (t : ℝ) (k : ℤ) (z : ℂ) := spin t k (conj z)

theorem sigma_norm (p : ℤ) : ‖(sigma p : ℂ)‖ = 1 := by
  unfold sigma
  split <;> simp

theorem alpha_pos (hn : 3 ≤ n) : 0 < alpha n := mul_pos zero_lt_two (angle hn).1
theorem alpha_mul (hn : 3 ≤ n) : (n:ℝ)*alpha n = π := angle_mul hn

theorem cis_neg' (t : ℝ) : cis (-t) = conj (cis t) := by
  simp [cis, ← exp_conj]

theorem rot_add (n : ℕ) (x y : ℤ) : rot n (x+y) = rot n x * rot n y := by
  rw [rot, Int.cast_add, add_mul, cis_add]
  rfl

theorem rot_neg (n : ℕ) (x : ℤ) : rot n (-x) = conj (rot n x) := by
  rw [rot, Int.cast_neg, neg_mul, cis_neg']
  rfl

theorem rot_zero (n : ℕ) : rot n 0 = 1 := by simp [rot,cis]

theorem rot_half (hn : 3 ≤ n) : rot n n = -1 := by
  rw [rot, Int.cast_natCast, alpha_mul hn, cis, exp_pi_mul_I]

theorem rot_cycle (hn : 3 ≤ n) : rot n (2*n) = 1 := by
  rw [two_mul, rot_add, rot_half hn, neg_mul_neg, one_mul]

theorem rot_even (hn : 3 ≤ n) (hx : x%2 = 0) : rot n x ∈ crown n 1 := by
  have e : (rot n x)^n = cis ((x:ℝ)*π) := by
    rw [rot, cis, cis, ← exp_natCast_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul,
      show (n:ℝ) * (x*alpha n) = x*π by rw [mul_left_comm,alpha_mul hn]]
  change (rot n x)^n = 1^n
  rw [e,one_pow]
  obtain ⟨k,hk⟩ := Int.even_iff.mpr hx
  rw [hk,cis,show (↑(((k+k:ℤ):ℝ)*π):ℂ)*I = k*(2*(π:ℂ)*I) by push_cast; ring,
    exp_intCast_mul,exp_two_pi_mul_I,one_zpow]

theorem node_vertex (hn : 3 ≤ n) (ho : Odd n) (hx : x%2 = p) :
    node n p x ∈ crown n 1 := by
  rw [node, sigma]
  split
  · next hp => simpa using rot_even (x := x) hn (by omega)
  · next hp =>
    have he : (x+n)%2 = 0 := by obtain ⟨k,hk⟩ := ho; omega
    simpa [rot_add, rot_half hn] using rot_even hn he

theorem node_norm (n : ℕ) (p x : ℤ) : ‖node n p x‖ = 1 := by
  rw [node, norm_mul, sigma_norm, rot, cis_norm, one_mul]

theorem node_neg (n : ℕ) (p x : ℤ) : node n p (-x) = conj (node n p x) := by
  rw [node,node,rot_neg,map_mul,conj_ofReal]

theorem node_add (n : ℕ) (p x c : ℤ) : node n p (x+c) = rot n c * node n p x := by
  rw [node,node,rot_add]
  ring

theorem node_sub (n : ℕ) (p x c : ℤ) : node n p (x-c) = conj (rot n c) * node n p x := by
  rw [sub_eq_add_neg,node_add,rot_neg]

theorem node_cycle (hn : 3 ≤ n) (p x : ℤ) : node n p (x-2*n) = node n p x := by
  rw [node_sub,rot_cycle hn,map_one,one_mul]

theorem rot_index (hn : 3 ≤ n) (ho : Odd n) (hu : u ∈ crown n 1) (hne : u ≠ 1) :
    ∃ c : ℤ, (0 < c ∧ c < n ∧ c%2 = 0) ∧ (u = rot n c ∨ u = conj (rot n c)) := by
  let : NeZero n := ⟨ho.pos.ne'⟩
  obtain ⟨j,hj,he⟩ := (root_primitive ho.pos).eq_pow_of_pow_eq_one
    (show u^n = 1 from Eq.trans hu (one_pow n))
  have hj₀ : 0 < j := Nat.pos_of_ne_zero fun h => hne (by rw [← he, h,pow_zero])
  have hr : u = rot n (2*j) := by
    rw [← he,root_pow,rot]
    congr 1
    unfold step alpha theta
    push_cast
    ring
  obtain ⟨k,hk⟩ := ho
  by_cases h : 2*j < n
  · exact ⟨2*j,by omega,.inl hr⟩
  refine ⟨2*n-2*j,by omega,.inr ?_⟩
  rw [← rot_neg, show -(2*(n:ℤ)-2*j) = 2*j + -(2*n) by ring,
    rot_add,rot_neg,rot_cycle hn,map_one,mul_one,hr]

theorem coeff_norm (k : ℤ) : ‖coeff k‖ = 1 := cis_norm _

theorem coeff_add (j k : ℤ) : coeff (j+k) = coeff j * coeff k := by
  rw [coeff, Int.cast_add, add_mul, add_div, cis_add]
  rfl

theorem coeff_neg (k : ℤ) : coeff (-k) = conj (coeff k) := by
  rw [coeff, Int.cast_neg, neg_mul, neg_div, cis_neg']
  rfl

theorem spin_add (t : ℝ) (j k : ℤ) (z : ℂ) :
    spin t j (spin t k z) = spin t (j+k) z := by
  unfold spin
  rw [coeff_add]
  ring

theorem spin_zero (t : ℝ) (z : ℂ) : spin t 0 z = z := by simp [spin,coeff,cis]

theorem spin_conj (t : ℝ) (k : ℤ) (z : ℂ) :
    conj (spin t k z) = spin t (-k) (conj z) := by
  simp only [spin, coeff_neg, map_add, map_sub, map_mul, conj_ofReal]

theorem spin_two (t : ℝ) (z : ℂ) : spin t (-4) z = spin t 2 z := by
  have h : coeff 6 = 1 := by
    rw [coeff, show (6:ℤ)*π/3 = 2*π by push_cast; ring, cis, ofReal_mul, ofReal_ofNat,
      exp_two_pi_mul_I]
  have e := coeff_add (-4) 6
  rw [h, mul_one, show (-4:ℤ)+6 = 2 by rfl] at e
  rw [spin,spin,e]

theorem reflect_twice (t : ℝ) (k : ℤ) (z : ℂ) : reflect t k (reflect t k z) = z := by
  rw [reflect,reflect,spin_conj,conj_conj,spin_add,add_neg_cancel,spin_zero]

theorem reflect_dist (t : ℝ) (k : ℤ) (z w : ℂ) :
    dist (reflect t k z) (reflect t k w) = dist z w := by
  simp only [reflect,spin,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,
    sub_sub_sub_cancel_right,← map_sub,norm_mul,coeff_norm,one_mul,norm_conj]

end Poly.FiveCorners
