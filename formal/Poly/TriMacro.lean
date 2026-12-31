module

public import Poly.TriMacroData

@[expose] public section

/-! Verify the order-48 certificate without a search or an inverse table.
Reflecting the downward triangles into the other half of a 48 by 48
square gives distinct bit indices. Only in-bounds entries can set bits.
All 2304 bits are set, so counting labels also excludes any overlap. -/
namespace Poly.TriBoard.Macro

private def code (z : Point × Bool) : ℕ :=
  let t := z.1.1 + 48 * z.1.2
  if z.2 then (2303 - t).toNat else t.toNat

private def valid (z : Point × Bool) : Prop := z.1 ∈ board 48 z.2

private instance (z : Point × Bool) : Decidable (valid z) := by
  unfold valid board
  simp only [Set.mem_ofPred_eq]
  infer_instance

private def mark (z : Point × Bool) : ℕ := if valid z then 1 <<< code z else 0

private def sweep (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sweep f n ||| f n

private def label (x y : ℕ) : Label :=
  if x = 0 then .inl (Fin.ofNat 48 y)
  else .inr ((Fin.ofNat 188 (4 * (x-1) + y/12),Fin.ofNat 3 (y/4)),
    decide (y%4 ≥ 2),decide (y%2 = 1))

private def bits := sweep (fun x => sweep (fun y => mark (pos (label x y))) 48) 48

set_option maxHeartbeats 2000000 in
private theorem full : bits = (1 <<< 2304) - 1 := by decide +kernel

private theorem swept {k : ℕ} {f : ℕ → ℕ} {n : ℕ}
    (h : (sweep f n).testBit k) : ∃ i, (f i).testBit k := by
  induction n with
  | zero => simp [sweep] at h
  | succ n ih =>
    rw [sweep,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim ih (fun h' => ⟨n,h'⟩)

set_option exponentiation.threshold 2304 in
private theorem hit (k : Fin 2304) :
    ∃ i, (pos i).1 ∈ board 48 (pos i).2 ∧ code (pos i) = k.val := by
  have h : bits.testBit k.val := by
    rw [full,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true k.isLt
  obtain ⟨x,hx⟩ := swept h
  obtain ⟨y,hy⟩ := swept hx
  refine ⟨label x y,?_⟩
  simp only [mark] at hy
  split at hy
  next hg =>
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at hy
    exact ⟨hg,of_decide_eq_true hy⟩
  next => simp at hy

private theorem exact_labels : ∃ e : Fin 2304 ≃ Label, ∀ k,
    (pos (e k)).1 ∈ board 48 (pos (e k)).2 ∧ code (pos (e k)) = k.val := by
  choose f hf using hit
  have hi : Function.Injective f := by
    intro i j hij
    exact Fin.ext (by rw [← (hf i).2,← (hf j).2,hij])
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by simp [Label,Pair]⟩),hf⟩

theorem fits (i : Label) : (pos i).1 ∈ board 48 (pos i).2 := by
  obtain ⟨e,he⟩ := exact_labels
  obtain ⟨k,rfl⟩ := e.surjective i
  exact (he k).1

theorem inj : Function.Injective pos := by
  obtain ⟨e,he⟩ := exact_labels
  intro i j hij
  obtain ⟨k,rfl⟩ := e.surjective i
  obtain ⟨l,rfl⟩ := e.surjective j
  exact congrArg e (Fin.ext (by rw [← (he k).2,← (he l).2,hij]))

private theorem unique {p q : Point × Bool}
    (hp : p.1 ∈ board 48 p.2) (hq : q.1 ∈ board 48 q.2)
    (he : code p = code q) : p = q := by
  rcases p with ⟨⟨a,b⟩,u⟩
  rcases q with ⟨⟨c,d⟩,v⟩
  cases u <;> cases v <;> simp [board,code] at * <;> omega

theorem onto (p : Point) (b : Bool) (h : p ∈ board 48 b) :
    ∃ i, pos i = (p,b) := by
  have hl : code (p,b) < 2304 := by
    cases b <;> simp [board,code] at * <;> omega
  obtain ⟨i,hi,he⟩ := hit ⟨_,hl⟩
  exact ⟨i,unique hi h he⟩

end Poly.TriBoard.Macro
