module

public import Poly.TriGroupMoves

@[expose] public section

/-! The auxiliary period in §4.2 of triangle_more/result/证明.md.
The two constants B and C are obtained from B_j and the known common
value g of the descending products, by writing C = B⁻¹g. This removes
the need to assume the other two bent-piece equalities separately. -/

namespace Poly.TriGroup
open Function
variable {G : Type*} [Group G]

/-- The two ways of writing d, and the two identities interchanging
B and C at a shift by three, force a period of six. -/
theorem period_six {v d : ℤ → G} {B C : G}
    (hd : ∀ i, d i = v i * (v (i+1))⁻¹)
    (hd' : ∀ i, d i = (v i)⁻¹ * v (i-1))
    (hB : ∀ i, B * v (i+3) = v i * C)
    (hC : ∀ i, v (i+3) * B = C * v i) : Periodic d 6 := by
  have hi (i : ℤ) : C * (v (i+3))⁻¹ = (v i)⁻¹ * B := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hB, mul_inv_cancel_right]
  have hj (i : ℤ) : (v (i+3))⁻¹ * C = B * (v i)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hC, mul_inv_cancel_right]
  have left (i : ℤ) : B * d (i+3) = d i * B := by
    rw [hd, hd, ← mul_assoc, hB, mul_assoc, show i+3+1 = i+1+3 by omega, hi, mul_assoc]
  have right (i : ℤ) : d (i+3) * B = B * d i := by
    rw [hd', hd', mul_assoc, show i+3-1 = i-1+3 by omega, hC, ← mul_assoc, hj, mul_assoc]
  intro i
  apply mul_left_cancel (a := B)
  rw [show i+6 = i+3+3 by omega, left, right]

variable {m : ℕ} {a b : ℤ → G}

/-- The letter at index i(m+1), raised to (m+1). -/
def v (m : ℕ) (a : ℤ → G) (i : ℤ) := a (i * (m+1)) ^ (m+1)
def d (m : ℕ) (a : ℤ → G) (i : ℤ) := v m a i * (v m a (i+1))⁻¹

theorem square (hp : ∀ j, a j ^ (2*m+1) = 1) (j : ℤ) :
    a j ^ (m+1) * a j ^ (m+1) = a j := by
  rw [← pow_add, show m+1+(m+1) = 2*m+1+1 by omega, pow_succ, hp, one_mul]

theorem v_period (ha : Periodic a ((2*m+1 : ℕ) : ℤ)) : Periodic (v m a) ((2*m+1 : ℕ) : ℤ) := by
  intro i
  unfold v
  rw [add_mul, mul_comm ((2*m+1 : ℕ) : ℤ)]
  have h := ha.nat_mul (m+1) (i*(m+1))
  rw [Nat.cast_add, Nat.cast_one] at h
  rw [h]

theorem d_alt (ha : Periodic a ((2*m+1 : ℕ) : ℤ))
    (hp : ∀ j, a j ^ (2*m+1) = 1)
    (hf : ∀ j, a j ^ (m+1) = a (j+m+1) * a (j+1) ^ m) (i : ℤ) :
    d m a i = (v m a i)⁻¹ * v m a (i-1) := by
  have hi : (i-1)*((m:ℤ)+1)+m+1 = i*(m+1) := by ring
  have hj : (i-1)*((m:ℤ)+1)+1 = (i+1)*(m+1) - ((2*m+1:ℕ) : ℤ) := by
    push_cast
    ring
  have hu (j : ℤ) : (a j ^ (m+1))⁻¹ = a j ^ m := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show m+1+m = 2*m+1 by omega, hp]
  rw [eq_inv_mul_iff_mul_eq, d, ← mul_assoc]
  unfold v
  rw [square hp, hu, hf ((i-1)*(m+1)), hi, hj, ha.sub_eq]

private theorem constant_B
    (hf : ∀ j, a j ^ (m+1) = a (j+m+1) * a (j+1) ^ m)
    (hb : ∀ j, b j * a (j+m+1) = b (j+1) * a (j+1)) :
    ∃ B, ∀ j, b j * a j ^ (m+1) = B := by
  let F (j : ℤ) := b j * a j ^ (m+1)
  have h : Periodic F 1 := by
    intro j
    dsimp only [F]
    rw [hf j, ← mul_assoc, hb, mul_assoc, ← pow_succ']
  exact ⟨F 0, at_zero h⟩

private theorem interchange {g : G}
    (ha : Periodic a ((2*m+1 : ℕ) : ℤ))
    (hp : ∀ j, a j ^ (2*m+1) = 1)
    (hf : ∀ j, a j ^ (m+1) = a (j+m+1) * a (j+1) ^ m)
    (hb : ∀ j, b j * a (j+m+1) = b (j+1) * a (j+1))
    (hr : ∀ j, b j * b (j+m+1) * a (j+1) = g)
    (hl : ∀ j, b (j+m+1) * a (j+1) * b j = g) :
    ∃ B C, (∀ i, B * v m a (i+3) = v m a i * C) ∧
      (∀ i, v m a (i+3) * B = C * v m a i) := by
  obtain ⟨B, hB⟩ := constant_B hf hb
  have hstep (j : ℤ) : a j ^ (m+1) * a (j+1) ^ (m+1) = a (j+m+1) := by
    rw [hf j, mul_assoc, ← pow_add, show m+(m+1) = 2*m+1 by omega, hp, mul_one]
  have ht (i : ℤ) : B * v m a (i+3) =
      b (i*(m+1)+m+1) * a (i*(m+1)+1) := by
    let j := i*((m:ℤ)+1)
    have he : (i+3)*((m:ℤ)+1) = j+m+1+1+((2*m+1:ℕ):ℤ) := by
      unfold j
      push_cast
      ring
    unfold v
    rw [he, ha, ← hB (j+m+1), mul_assoc, hstep,
      show j + m + 1 + m + 1 = j + 1 + ((2*m+1:ℕ) : ℤ) by omega, ha]
  refine ⟨B, B⁻¹*g, ?_, ?_⟩
  · intro i
    apply mul_left_cancel (a := b (i*(m+1)))
    rw [ht, ← mul_assoc, hr, ← mul_assoc]
    unfold v
    rw [hB, mul_inv_cancel_left]
  · intro i
    apply mul_left_cancel (a := B)
    rw [← mul_assoc B (v _ _ _), ht, mul_assoc B⁻¹, mul_inv_cancel_left]
    unfold v
    rw [← hB (i*(m+1)), ← mul_assoc, hl]

/-- Oddness of q lets us pass from the periods q and six to a period
of three, whether or not three actually divides q. -/
theorem period_three {g : G}
    (ha : Periodic a ((2*m+1 : ℕ) : ℤ))
    (hp : ∀ j, a j ^ (2*m+1) = 1)
    (hf : ∀ j, a j ^ (m+1) = a (j+m+1) * a (j+1) ^ m)
    (hb : ∀ j, b j * a (j+m+1) = b (j+1) * a (j+1))
    (hr : ∀ j, b j * b (j+m+1) * a (j+1) = g)
    (hl : ∀ j, b (j+m+1) * a (j+1) * b j = g) :
    Periodic (d m a) ((2*m+1 : ℕ) : ℤ) ∧ Periodic (d m a) 3 := by
  obtain ⟨B, C, hB, hC⟩ := interchange ha hp hf hb hr hl
  have hv := v_period ha
  have hd : Periodic (d m a) ((2*m+1 : ℕ) : ℤ) := by
    intro i
    unfold d
    rw [hv, add_right_comm, hv]
  have h₆ := period_six (fun _ => rfl) (d_alt ha hp hf) hB hC
  refine ⟨hd, ?_⟩
  convert (hd.nat_mul 3).sub_period (h₆.nat_mul m) using 1
  omega

end Poly.TriGroup
