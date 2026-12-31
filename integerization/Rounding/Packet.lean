module

public import Rounding.Transit

@[expose] public section
/-! Algebra of finite sums of bounded local circulations. -/
noncomputable section
namespace Rounding.Graph.Packed
open scoped Classical
open Finset
variable {V E ι : Type} {G : Graph V E} {S : Finset E} {d R : ℕ} {π : V → Grid d}
  {M N : ℝ} {z w : E → ℝ}

theorem of_fintype [Fintype ι] (a : ι → E → ℝ) (hbal : ∀ i, G.Bal S (a i))
    (hloc : ∀ i, ∀ e ∈ S, ∀ e' ∈ S, a i e ≠ 0 → a i e' ≠ 0 →
      π (G.src e') ∈ box (π (G.src e)) R)
    (hsum : ∀ e ∈ S, ∑ i, a i e = z e) (habs : ∀ e ∈ S, ∑ i, |a i e| ≤ M) :
    G.Packed S π R M z := by
  let b := (Fintype.equivFin ι).symm
  refine ⟨_,fun i => a (b i),fun i => hbal _,fun i => hloc _,?_,?_⟩
  · exact fun e he => (b.sum_comp fun i => a i e).trans (hsum e he)
  · exact fun e he => (b.sum_comp fun i => |a i e|).le.trans (habs e he)

theorem of_finset (I : Finset ι) (a : ι → E → ℝ) (hbal : ∀ i ∈ I, G.Bal S (a i))
    (hloc : ∀ i ∈ I, ∀ e ∈ S, ∀ e' ∈ S, a i e ≠ 0 → a i e' ≠ 0 →
      π (G.src e') ∈ box (π (G.src e)) R)
    (hsum : ∀ e ∈ S, ∑ i ∈ I, a i e = z e) (habs : ∀ e ∈ S, ∑ i ∈ I, |a i e| ≤ M) :
    G.Packed S π R M z := by
  refine of_fintype (fun i : I => a i) (fun i => hbal _ i.2) (fun i => hloc _ i.2) ?_ ?_
  · exact fun e he => (sum_attach I fun i => a i e).trans (hsum e he)
  · exact fun e he => (sum_attach I fun i => |a i e|).le.trans (habs e he)

theorem bal (h : G.Packed S π R M z) : G.Bal S z := by
  obtain ⟨n,a,hb,_,hs,_⟩ := h
  intro p
  calc
    _ = ∑ e ∈ S, ∑ i, a i e * (p (G.dst e) - p (G.src e)) := by
      apply sum_congr rfl
      intro e he
      rw [← hs e he, sum_mul]
    _ = _ := by rw [sum_comm]; exact sum_eq_zero fun i _ => hb i p

theorem congr (h : G.Packed S π R M z) (heq : ∀ e ∈ S, z e = w e) :
    G.Packed S π R M w := by
  obtain ⟨n,a,hb,hl,hs,ha⟩ := h
  exact ⟨n,a,hb,hl,fun e he => (hs e he).trans (heq e he),ha⟩

theorem mono (h : G.Packed S π R M z) (hm : M ≤ N) : G.Packed S π R N z := by
  obtain ⟨n,a,hb,hl,hs,ha⟩ := h
  exact ⟨n,a,hb,hl,hs,fun e he => (ha e he).trans hm⟩

theorem zero (hm : 0 ≤ M) : G.Packed S π R M 0 := by
  refine ⟨0,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,?_⟩
  · simp
  · intro e _
    simpa using hm

theorem add (h : G.Packed S π R M z) (h' : G.Packed S π R N w) :
    G.Packed S π R (M+N) (z+w) := by
  obtain ⟨m,a,hb,hl,hs,ha⟩ := h
  obtain ⟨n,b,hb',hl',hs',ha'⟩ := h'
  refine of_fintype (Sum.elim a b) (Sum.rec hb hb') (Sum.rec hl hl') ?_ ?_
  · intro e he
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (hs e he) (hs' e he)
  · intro e he
    rw [Fintype.sum_sum_type]
    exact add_le_add (ha e he) (ha' e he)

theorem smul (h : G.Packed S π R M z) (c : ℝ) :
    G.Packed S π R (|c| * M) (fun e => c * z e) := by
  obtain ⟨n,a,hb,hl,hs,ha⟩ := h
  refine ⟨n,fun i e => c*a i e,?_,?_,?_,?_⟩
  · intro i p
    simp only [mul_assoc, ← mul_sum, hb i p, mul_zero]
  · intro i e he e' he' h₁ h₂
    exact hl i e he e' he' (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)
  · intro e he
    rw [← mul_sum, hs e he]
  · intro e he
    simp only [abs_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (ha e he) (abs_nonneg _)

theorem sum (I : Finset ι) (a : ι → E → ℝ) (h : ∀ i ∈ I, G.Packed S π R M (a i)) :
    G.Packed S π R (I.card * M) (fun e => ∑ i ∈ I, a i e) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [card_empty, Nat.cast_zero, zero_mul, sum_empty]
    exact zero (le_refl 0)
  | @insert i I hi ih =>
    have h₁ := h i (mem_insert_self i I)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (h₁.add h₂).congr fun e _ => by rw [Pi.add_apply, sum_insert hi]

theorem avg (I : Finset ι) (a : ι → E → ℝ) (hI : I.Nonempty)
    (h : ∀ i ∈ I, G.Packed S π R M (a i)) :
    G.Packed S π R M (fun e => (∑ i ∈ I, a i e)/(I.card : ℝ)) := by
  have hp : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  have h₀ := (sum I a h).smul (I.card : ℝ)⁻¹
  rw [abs_of_pos (inv_pos.mpr hp), ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] at h₀
  exact h₀.congr fun _ _ => by rw [div_eq_mul_inv, mul_comm]
end Rounding.Graph.Packed
