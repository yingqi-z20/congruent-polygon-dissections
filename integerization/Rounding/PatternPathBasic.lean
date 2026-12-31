module

public import Rounding.Pattern

@[expose] public section

/-! Offsets within n signed steps, allowing every formal generator at every point. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {d B n m : ℕ} {z z' : ℂ} {P : Pattern Γ I S T}

def steps (P : Pattern Γ I S T) : ℕ → Finset Γ
  | 0 => {0}
  | n+1 => P.steps n ∪ ((P.steps n).biUnion fun a =>
      Finset.univ.biUnion fun i => {a + P.v i, a - P.v i})

theorem mem_steps_succ {a : Γ} :
    a ∈ P.steps (n+1) ↔ a ∈ P.steps n ∨
      ∃ b ∈ P.steps n, ∃ i, a = b + P.v i ∨ a = b - P.v i := by
  simp only [steps,Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_univ,true_and]

theorem steps_mono (P : Pattern Γ I S T) (h : m ≤ n) : P.steps m ⊆ P.steps n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact fun _ ha => mem_steps_succ.mpr (.inl (ih ha))

theorem zero_mem_steps (P : Pattern Γ I S T) (n : ℕ) : (0:Γ) ∈ P.steps n :=
  P.steps_mono (Nat.zero_le n) (by simp [steps])

theorem add_mem_steps {a : Γ} (h : a ∈ P.steps n) (i : I) : a + P.v i ∈ P.steps (n+1) :=
  mem_steps_succ.mpr (.inr ⟨a,h,i,.inl rfl⟩)

theorem sub_mem_steps {a : Γ} (h : a ∈ P.steps n) (i : I) : a - P.v i ∈ P.steps (n+1) :=
  mem_steps_succ.mpr (.inr ⟨a,h,i,.inr rfl⟩)

theorem link_steps {x y : P.V z} (h : (P.graph z).Link x y n) :
    y.val.2 - x.val.2 ∈ P.steps n := by
  induction n generalizing x with
  | zero =>
    rw [Graph.Link] at h
    rw [h,sub_self]
    exact P.zero_mem_steps _
  | succ n ih =>
    rw [Graph.Link] at h
    rcases h with rfl|⟨e,⟨rfl,ht⟩|⟨rfl,ht⟩⟩
    · rw [sub_self]
      exact P.zero_mem_steps _
    · have hu := add_mem_steps (ih ht) e.val.1
      change y.val.2 - (e.val.2 + P.v e.val.1) + P.v e.val.1 ∈ P.steps (n+1) at hu
      rw [← sub_sub,sub_add_cancel] at hu
      exact hu
    · have hu := sub_mem_steps (ih ht) e.val.1
      rw [sub_sub] at hu
      exact hu

theorem link_steps_of_zero {x y : P.V z} (h₀ : x.val.2 = 0) (h : (P.graph z).Link x y n) :
    y.val.2 ∈ P.steps n := by
  simpa only [h₀,sub_zero] using link_steps h

structure Agree (P : Pattern Γ I S T) (z z' : ℂ) (n : ℕ) : Prop where
  layer : ∀ a ∈ P.steps n, ∀ u, z + (a:ℂ) ∈ P.layer u ↔ z' + (a:ℂ) ∈ P.layer u
  legal : ∀ a ∈ P.steps n, ∀ i, z + (a:ℂ) ∈ P.legal i ↔ z' + (a:ℂ) ∈ P.legal i

theorem Agree.symm (h : P.Agree z z' n) : P.Agree z' z n :=
  ⟨fun a ha u => (h.layer a ha u).symm,fun a ha i => (h.legal a ha i).symm⟩

theorem Agree.mono (h : P.Agree z z' n) (hle : m ≤ n) : P.Agree z z' m :=
  ⟨fun a ha => h.layer a (P.steps_mono hle ha),fun a ha => h.legal a (P.steps_mono hle ha)⟩

end Rounding.Pattern
