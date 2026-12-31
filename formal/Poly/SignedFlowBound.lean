module

public import Poly.SignedFlowJumps

@[expose] public section

/-! Uniform polynomial control. The exponent is chosen before the
order, without any regularity assumption on the folded path choices. -/

noncomputable section
namespace Poly.Signed.Flow

def Bound (f : ℕ → ℕ) := ∃ b : ℕ, ∀ n : ℕ, 3 ≤ n → f n ≤ n^b

namespace Bound
variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : Bound (fun _ => c) :=
  ⟨c,fun n hn => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n) _)⟩

theorem var : Bound (fun n => n) := ⟨1,by simp⟩

theorem add (h : Bound f) (h' : Bound g) : Bound (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨max a b+1,fun n hn => ?_⟩
  have hl : f n ≤ n^(max a b) :=
    (ha _ hn).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
  have hr : g n ≤ n^(max a b) :=
    (hb _ hn).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
  rw [pow_succ']
  exact (Nat.add_le_add hl hr).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega))

theorem mul (h : Bound f) (h' : Bound g) : Bound (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨a+b,fun n hn => by rw [pow_add]; exact Nat.mul_le_mul (ha n hn) (hb n hn)⟩

theorem pow (h : Bound f) (c : ℕ) : Bound (fun n => (f n)^c) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a*c,fun n hn => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha n hn) _⟩

end Bound

/-- A common bound for term count and comparisons per term. -/
def work (n p q m j k R : ℕ) := testBound n p q j k R +
  n*((p+q)*patchBound n p q j k R + m*patchBound n p q j k R)

open Poly.Signed.Flow.Bound in
theorem work_bound (p q m j k R : ℕ) : Bound (fun n => work n p q m j k R) := by
  have h := ((const 2).mul var).add (const 1)
  have ht := var.mul (const 3)
  have hv := (h.pow (k+lengthBound j k R)).mul ((const (p+q)).mul (ht.add ht))
  have ha := (var.mul var).add (var.mul ((h.pow k).mul ht))
  have hb := ((const 3).add ((ht.add ht).add var)).add (ha.add (ha.add hv))
  have hc := ((hb.add (const 1)).pow 2).mul (const (lengthBound j k R))
  exact hb.add (var.mul (((const (p+q)).mul hc).add ((const m).mul hc)))

end Poly.Signed.Flow
