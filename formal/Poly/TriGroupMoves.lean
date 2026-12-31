module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The word reductions of §§4.3–4.4 of triangle_more/result/证明.md.
Indices are integers and all products are ordered. In the case q = 3k
we keep two unfinished indices after each block of six, which avoids
having to construct a list of elementary reductions explicitly. -/

namespace Poly.TriGroup
open Function

variable {G : Type*} [Group G] {v d : ℤ → G} {q : ℕ}

/-- A sequence of period one on the integers is constant. -/
theorem at_zero {α : Type*} {f : ℤ → α} (h : Periodic f 1) (i : ℤ) : f i = f 0 := by
  simpa only [Int.cast_id, mul_one] using h.int_mul_eq i

theorem move_pair
    (hd : ∀ i, d i = v i * (v (i + 1))⁻¹)
    (hd' : ∀ i, d i = (v i)⁻¹ * v (i - 1))
    {i j : ℤ} (h : d (i+1) = d (j-1)) :
    v i * v j = v (i+1) * v (j-1) := by
  rw [hd' (i+1), hd (j-1), add_sub_cancel_right, sub_add_cancel] at h
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul, inv_inv] at h
  exact h

private theorem reduce_pair
    (h : ∀ i j, v i * v j = v (i+1) * v (j-1)) (x y : ℤ) :
    v x * v y = v 0 * v (y+x) := by
  let f (t : ℤ) := v (x-t) * v (y+t)
  have hf : Periodic f 1 := by
    intro t
    dsimp only [f]
    rw [h, show x-(t+1)+1 = x-t by omega, show y+(t+1)-1 = y+t by omega]
  simpa [f] using (at_zero hf x).symm

private theorem reduce_free
    (h : ∀ i j, v i * v j = v (i+1) * v (j-1))
    {p : ℕ → G} (h0 : p 0 = 1)
    (hs : ∀ n, p (n+1) = p n * v (-2*n) * v (-2*n)) (n : ℕ) :
    v 0 * p n = v 0 ^ (2*n) * v (-2*n*(n-1)) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs, ← mul_assoc, ← mul_assoc, ih, mul_assoc (v 0 ^ (2*n)) (v _) (v _), reduce_pair h,
      ← mul_assoc, mul_assoc _ (v _) (v _), reduce_pair h, ← mul_assoc,
      show 2*(n+1) = 2*n+1+1 by omega, pow_succ, pow_succ]
    push_cast
    ring_nf

/-- The two elementary moves when the modulus is three. -/
def Moves (v : ℤ → G) : Prop :=
  ∀ i j : ℤ, (j-i) % 3 = 2 → v i * v j = v (i+1) * v (j-1)

theorem Moves.back (h : Moves v) (i j : ℤ) (he : (j-i) % 3 = 0) :
    v i * v j = v (i-1) * v (j+1) := by
  simpa using (h (i-1) (j+1) (by omega)).symm

theorem Moves.triple (h : Moves v) (x y z : ℤ) :
    v (3*x) * v (3*y) * v (3*z) = v 0 * v (3*(y+2*x)) * v (3*(z-x)) := by
  let f (t : ℤ) := v (3*x-t) * v (3*y+2*t) * v (3*z-t)
  have hf : Periodic f 1 := by
    intro t
    dsimp only [f]
    symm
    rw [h.back (3*x-t) (3*y+2*t) (by omega), mul_assoc,
      h (3*y+2*t+1) (3*z-t) (by omega), ← mul_assoc,
      show 3*x-t-1 = 3*x-(t+1) by omega, show 3*y+2*t+1+1 = 3*y+2*(t+1) by omega,
      show 3*z-t-1 = 3*z-(t+1) by omega]
  have ht := (at_zero hf (3*x)).symm
  dsimp only [f] at ht
  rw [sub_self, show 3*y+2*(3*x) = 3*(y+2*x) by omega,
    show 3*z-3*x = 3*(z-x) by omega] at ht
  simpa using ht

theorem Moves.six (h : Moves v) (i : ℤ) :
    v (i-2) * v (i-2) * v (i-4) * v (i-4) =
      v (i-3) * v i * v (i-6) * v (i-3) := by
  rw [h.back (i-2) (i-2) (by omega), mul_assoc _ (v (i-4)) (v (i-4)),
    h.back (i-4) (i-4) (by omega), ← mul_assoc, mul_assoc _ (v (i-2+1)) _,
    h (i-2+1) (i-4-1) (by omega), ← mul_assoc]
  ring_nf

private theorem Moves.roll (h : Moves v) (x y z : ℤ) (P : G) :
    P * v (3*x) * v (3*y) * v (3*z) =
      P * v 0 * v (3*(y+2*x)) * v (3*(z-x)) := by
  rw [mul_assoc P, mul_assoc P, h.triple, ← mul_assoc P, ← mul_assoc P]

private theorem Moves.batch (h : Moves v) (x y i : ℤ) (P : G) :
    P * v (3*x) * v (3*y) * v (3*i) * v (3*i) *
      v (3*i-2) * v (3*i-2) * v (3*i-4) * v (3*i-4) =
    P * v 0 ^ 6 * v (3*(7*x+6*y+15*i-5)) * v (3*(-6*x-5*y-9*i+1)) := by
  have ht (A : G) :
      A * v (3*i-2) * v (3*i-2) * v (3*i-4) * v (3*i-4) =
        A * v (3*(i-1)) * v (3*i) * v (3*(i-2)) * v (3*(i-1)) := by
    simpa only [← mul_assoc, show 3*i-3 = 3*(i-1) by omega, show 3*i-6 = 3*(i-2) by omega]
      using congrArg (A * ·) (h.six (3*i))
  rw [ht, h.roll x y, h.roll _ _ _ (P * v 0), h.roll _ _ _ (P * v 0 * v 0),
    h.roll _ _ _ (P * v 0 * v 0 * v 0), h.roll _ _ _ (P * v 0 * v 0 * v 0 * v 0),
    h.roll _ _ _ (P * v 0 * v 0 * v 0 * v 0 * v 0)]
  simp only [show 6 = (0:ℕ)+1+1+1+1+1+1 by rfl, pow_succ, pow_zero, one_mul, ← mul_assoc]
  ring_nf

/-- The last two unfinished indices, after dividing them by three.
Their sum and first moment give exactly the two invariants in §4.4. -/
private def penult (l : ℤ) := -12*l^3 + 9*l^2 - 2*l
private def last (l : ℤ) := 12*l^3 - 15*l^2 + 4*l

private theorem Moves.reduce (h : Moves v)
    {p : ℕ → G} (h0 : p 0 = 1)
    (hs : ∀ n, p (n+1) = p n * v (-2*n) * v (-2*n)) (l : ℕ) :
    v 0 * v 0 * p (3*l) = v 0 ^ (6*l) * v (3*penult l) * v (3*last l) := by
  induction l with
  | zero => simp [h0, penult, last]
  | succ l ih =>
    rw [show 3*(l+1) = 3*l+1+1+1 by omega, hs, hs, hs]
    simp only [← mul_assoc]
    rw [ih]
    push_cast
    rw [show -2*(3*(l:ℤ)+2) = 3*(-2*l)-4 by omega,
      show -2*(3*(l:ℤ)+1) = 3*(-2*l)-2 by omega,
      show -2*(3*(l:ℤ)) = 3*(-2*l) by omega, h.batch, ← pow_add]
    unfold penult last
    ring_nf

omit [Group G] in
private theorem period_one (hd3 : Periodic d 3) (hdq : Periodic d q)
    (hq : ¬ 3 ∣ q) : Periodic d 1 := by
  have h : (q : ℤ) - (q / 3 : ℕ) * 3 = 1 ∨ ((q / 3 : ℕ) + 1 : ℤ) * 3 - q = 1 := by
    omega
  rcases h with h | h
  · rw [← h]
    exact hdq.sub_period (hd3.nat_mul _)
  · rw [← h]
    simpa only [Int.cast_id] using (hd3.int_mul ((q / 3 : ℕ) + 1)).sub_period hdq

/-- Abstract form of the slope reduction. The successive factors of p are
the squares at indices 0, −2, −4, … in the periodic sequence v. -/
theorem ordered_product_one (hv : Periodic v q) (hv0 : v 0 ^ q = 1)
    (hdq : Periodic d q) (hd3 : Periodic d 3)
    (hd : ∀ i, d i = v i * (v (i + 1))⁻¹)
    (hd' : ∀ i, d i = (v i)⁻¹ * v (i - 1))
    {p : ℕ → G} (h0 : p 0 = 1)
    (hs : ∀ n, p (n+1) = p n * v (-2*n) * v (-2*n)) : p q = 1 := by
  have hp : v 0 ^ (2*q) = 1 := by rw [mul_comm, pow_mul, hv0, one_pow]
  have hv' (t : ℤ) : v (t*q) = v 0 := by
    simpa only [Int.cast_id] using hv.int_mul_eq t
  by_cases hq : 3 ∣ q
  · have hm : Moves v := by
      intro i j hij
      apply move_pair hd hd'
      have h := hd3.int_mul ((j-i-2)/3) (i+1)
      rw [Int.cast_id, show i+1+(j-i-2)/3*3 = j-1 by omega] at h
      exact h.symm
    obtain ⟨k, rfl⟩ := hq
    have h := hm.reduce h0 hs k
    rw [show 2*(3*k) = 6*k by omega] at hp
    have ha : v (3*penult k) = v 0 := by
      convert hv' (-12*k^2 + 9*k - 2) using 2
      unfold penult
      push_cast
      ring
    have hb : v (3*last k) = v 0 := by
      convert hv' (12*k^2 - 15*k + 4) using 2
      unfold last
      push_cast
      ring
    rw [hp, ha, hb, one_mul] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  · have h₁ := period_one hd3 hdq hq
    have hm (i j : ℤ) := @move_pair G _ v d hd hd' i j
      ((at_zero h₁ _).trans (at_zero h₁ _).symm)
    have h := reduce_free hm h0 hs q
    rw [hp, one_mul, show -2*(q:ℤ)*(q-1) = (-2*(q-1))*q by ring, hv'] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)

end Poly.TriGroup
