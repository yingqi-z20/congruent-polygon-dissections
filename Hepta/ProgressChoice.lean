module
public import Hepta.ProgressSmall

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

def swap : Hub :=
  { M with
    x:=M.y
    y:=M.x
    first:=M.second
    second:=M.first
    cover:=fun i => by rcases M.cover i with h|h|h <;> simp [h] }

theorem swap_a : M.swap.a=M.b := rfl
theorem swap_b : M.swap.b=M.a := rfl

def next (hd : M.rev=false) : Hub :=
  { M with
    x:=M.y
    y:=M.z
    z:=M.x
    first:=M.second
    second:=hd
    cover:=fun i => by rcases M.cover i with h|h|h <;> simp [h] }

theorem next_a (hd : M.rev=false) : (M.next hd).a=M.b/M.a := by unfold a b;rw [div_div_div_cancel_right];rfl
theorem next_b (hd : M.rev=false) : (M.next hd).b=M.a⁻¹ := by rw [a,inv_div];rfl
theorem next_rev (hd : M.rev=false) : (M.next hd).rev=false := M.first

theorem no_single_third (hd : M.rev=false) : M.a^3≠1 ∧ M.b^3≠1 := by
  have aux (N : Hub) (hn : N.rev=false) : N.b^3≠1 := by
    have he := (N.next hn).no_third
    rwa [N.next_a,N.next_b,div_inv_eq_mul,div_mul_cancel] at he
  exact ⟨aux M.swap hd,aux M hd⟩

def AP : Prop :=
  M.a*M.b=1 ∨ (M.rev=false ∧ (M.a^2=M.b ∨ M.b^2=M.a))

theorem middle (ha : M.AP) :
    ∃ G : Hub, G.h=M.h ∧ G.rev=M.rev ∧ G.a*G.b=1 := by
  have aux (N : Hub) (hn : N.rev=false) (he : N.a^2=N.b) : (N.next hn).a*(N.next hn).b=1 := by
    rw [N.next_a,N.next_b,← he,pow_two,mul_div_cancel_right,mul_inv_cancel]
  rcases ha with he|⟨hd,he|he⟩
  · exact ⟨M,rfl,rfl,he⟩
  · exact ⟨M.next hd,rfl,(M.next_rev hd).trans hd.symm,aux _ hd he⟩
  exact ⟨M.swap.next hd,rfl,(M.swap.next_rev hd).trans hd.symm,aux M.swap hd he⟩

theorem ap_small (ha : M.AP) : M.h=9 ∨ M.h=12 ∨ M.h=15 ∨ M.h=18 := by
  obtain ⟨G,hg,_,he⟩ := M.middle ha
  rw [← hg]
  exact G.small_progression he

end Hepta.Mirror.Hub

