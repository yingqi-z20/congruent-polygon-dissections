module
public import Hepta.ResValue

@[expose] public section
namespace Hepta.Q84
open Complex
open scoped ComplexConjugate


open Polynomial Finset Matrix
abbrev F := ZMod 337
instance prime337 : Fact (Nat.Prime 337) := ⟨by decide +kernel⟩

theorem prim337 : IsPrimitiveRoot (37:F) 84 := by
  have h : ∀ j : Fin 84, 0 < j.val → (37:F)^j.val ≠ 1 := by decide +kernel
  exact IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (fun i hi hi' => h ⟨i,hi'⟩ hi)

/-- A common presentation by a rational function whose denominator is invertible
after specialization. -/
def Red (z a : ℂ) (b : F) : Prop := ∃ P Q : ℤ[X],
    aeval (37:F) Q ≠ 0 ∧ a * aeval z Q = aeval z P ∧ b * aeval (37:F) Q = aeval (37:F) P

namespace Red
variable {z a c : ℂ} {b d : F}

theorem poly (z : ℂ) (P : ℤ[X]) : Red z (aeval z P) (aeval (37:F) P) :=
  ⟨P,1,by simp⟩

theorem integer (z : ℂ) (i : ℤ) : Red z i i := by simpa using poly z (i:ℤ[X])
theorem natural (z : ℂ) (i : ℕ) : Red z i i := by simpa using poly z (i:ℤ[X])
theorem zero (z : ℂ) : Red z 0 0 := by simpa using integer z 0
theorem one (z : ℂ) : Red z 1 1 := by simpa using integer z 1
theorem gen (z : ℂ) : Red z z 37 := by simpa using poly z Polynomial.X

theorem add (h : Red z a b) (g : Red z c d) : Red z (a+c) (b+d) := by
  obtain ⟨P,Q,hq,h₁,h₂⟩ := h
  obtain ⟨R,S,hs,g₁,g₂⟩ := g
  refine ⟨P*S+Q*R,Q*S,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · simp only [map_mul,map_add,← h₁,← g₁]; ring
  · simp only [map_mul,map_add,← h₂,← g₂]; ring

theorem mul (h : Red z a b) (g : Red z c d) : Red z (a*c) (b*d) := by
  obtain ⟨P,Q,hq,h₁,h₂⟩ := h
  obtain ⟨R,S,hs,g₁,g₂⟩ := g
  refine ⟨P*R,Q*S,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · simp only [map_mul,← h₁,← g₁]; ring
  · simp only [map_mul,← h₂,← g₂]; ring

theorem neg (h : Red z a b) : Red z (-a) (-b) := by simpa using (integer z (-1)).mul h

theorem sub (h : Red z a b) (g : Red z c d) : Red z (a-c) (b-d) :=
  sub_eq_add_neg a c ▸ sub_eq_add_neg b d ▸ h.add g.neg

theorem pow (h : Red z a b) (i : ℕ) : Red z (a^i) (b^i) := by
  induction i with
  | zero => simpa using one z
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem ne (h : Red z a b) (hz : IsPrimitiveRoot z 84) (hb : b ≠ 0) : a ≠ 0 := by
  rintro rfl
  obtain ⟨P,Q,hq,h₁,h₂⟩ := h
  rw [zero_mul] at h₁
  exact mul_ne_zero hb hq (h₂.trans (transfer_cyclo hz prim337 (by decide) h₁.symm))

theorem inv (h : Red z a b) (hz : IsPrimitiveRoot z 84) (hb : b ≠ 0) : Red z a⁻¹ b⁻¹ := by
  have ha := h.ne hz hb
  obtain ⟨P,Q,hq,h₁,h₂⟩ := h
  exact ⟨Q,P,h₂ ▸ mul_ne_zero hb hq,by rw [← h₁,inv_mul_cancel_left₀ ha],
    by rw [← h₂,inv_mul_cancel_left₀ hb]⟩

theorem sum {I : Type*} (s : Finset I) {f : I → ℂ} {g : I → F}
    (h : ∀ i ∈ s, Red z (f i) (g i)) : Red z (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero z
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem prod {I : Type*} (s : Finset I) {f : I → ℂ} {g : I → F}
    (h : ∀ i ∈ s, Red z (f i) (g i)) : Red z (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one z
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) F}
    (h : ∀ i j, Red z (A i j) (B i j)) : Red z A.det B.det := by
  rw [det_apply',det_apply']
  exact sum _ fun _ _ => (integer _ _).mul (prod _ fun _ _ => h _ _)

theorem full {n : ℕ} (hz : IsPrimitiveRoot z 84) (x : Fin n → ℂ)
    (h : ∀ i : Fin n, ∃ r : Fin n → ℂ, (∀ j, Red z (r j) (if j=i then 1 else 0)) ∧
      ∑ j, r j * x j = 0) : x = 0 := by
  choose r hr hx using h
  let M := Matrix.of r
  have he : Red z M.det (1 : Matrix (Fin n) (Fin n) F).det := by
    apply det
    intro i j
    simpa only [Matrix.one_apply,eq_comm (a:=i) (b:=j),M,Matrix.of_apply] using hr i j
  exact Matrix.eq_zero_of_mulVec_eq_zero (he.ne hz (by simp)) (funext hx)

end Red
end Hepta.Q84


