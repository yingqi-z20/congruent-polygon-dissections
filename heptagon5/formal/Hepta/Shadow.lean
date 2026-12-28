module
public import Hepta.HighInt

@[expose] public section
namespace Hepta.High
open Complex
open scoped ComplexConjugate


/-- A common bounded sum of monomials at two roots of Φ₄₂. -/
inductive Shadow (z : ℂ) (N : ℕ) : ℂ → Res N → ℕ → Prop
  | term (c : ℤ) (i : ℕ) : Shadow z N (c*z^i) (c*(N:Res N)^i) c.natAbs
  | add {a b : ℂ} {u v : Res N} {k l : ℕ} (h : Shadow z N a u k) (g : Shadow z N b v l) :
      Shadow z N (a+b) (u+v) (k+l)

namespace Shadow
variable {z a b : ℂ} {N k l : ℕ} {u v : Res N}

theorem int (c : ℤ) : Shadow z N c c c.natAbs := by simpa using term (z:=z) (N:=N) c 0

theorem zero : Shadow z N 0 0 0 := by simpa using int (z:=z) (N:=N) 0

theorem atom (i : ℕ) : Shadow z N (z^i) ((N:Res N)^i) 1 := by
  simpa using term (z:=z) (N:=N) 1 i

theorem neg (h : Shadow z N a u k) : Shadow z N (-a) (-u) k := by
  induction h with
  | term c i => simpa using term (z:=z) (N:=N) (-c) i
  | add _ _ ih ig => simpa only [neg_add] using ih.add ig

theorem mul_term (h : Shadow z N a u k) (d : ℤ) (j : ℕ) :
    Shadow z N (a*(d*z^j)) (u*(d*(N:Res N)^j)) (k*d.natAbs) := by
  induction h with
  | term c i =>
    convert term (z:=z) (N:=N) (c*d) (i+j) using 1
    · push_cast; ring
    · push_cast; ring
    · exact (Int.natAbs_mul ..).symm
  | add _ _ ih ig => simpa only [add_mul] using ih.add ig

theorem mul (h : Shadow z N a u k) (g : Shadow z N b v l) :
    Shadow z N (a*b) (u*v) (k*l) := by
  induction g with
  | term c i => exact h.mul_term c i
  | add _ _ ih ig => simpa only [mul_add] using ih.add ig

theorem normal (hz : IsPrimitiveRoot z 42) (hn : 2 ≤ N) (h : Shadow z N a u k) :
    ∃ w : Vec, (∀ i, |w i| ≤ (k:ℤ)) ∧ ev z w = a ∧ ev (N:Res N) w = u := by
  induction h with
  | term c j =>
    refine ⟨fun i => c * power (j%42) i,?_,?_,?_⟩
    · intro i
      rw [abs_mul,Int.natCast_natAbs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (coeff_bound ⟨j%42,Nat.mod_lt _ (by decide)⟩ i) (abs_nonneg c)
    · rw [← ev_power z (prim hz) j]
      simp [ev,Finset.mul_sum,mul_assoc]
    · rw [← ev_power (N:Res N) (phi_res hn) j]
      simp [ev,Finset.mul_sum,mul_assoc]
  | add _ _ ih ig =>
    obtain ⟨v,hv,h₁,h₂⟩ := ih
    obtain ⟨w,hw,g₁,g₂⟩ := ig
    refine ⟨fun i => v i+w i,fun i => ?_,?_,?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add (hv i) (hw i))
    · rw [← h₁,← g₁]
      simp [ev,add_mul,Finset.sum_add_distrib]
    · rw [← h₂,← g₂]
      simp [ev,add_mul,Finset.sum_add_distrib]

theorem detect (h : Shadow z N a 0 k) (hz : IsPrimitiveRoot z 42) (hn : 2 ≤ N)
    (hk : 12*k < N) : a=0 := by
  obtain ⟨v,hv,ha,hb⟩ := h.normal hz hn
  rw [← ha]
  simp [ev,exact_eval hn hk v hv hb]

end Shadow
end Hepta.High

