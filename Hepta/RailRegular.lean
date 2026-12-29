module
public import Hepta.RailPhase
public import Hepta.RailPath

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Rail
variable {d : ℕ} (t : Table)

theorem main_track (hr : M.rev=false) (hd : orderOf M.bend=d)
    (ht : ∀ x, M.route w g t d x) (x : Circle) : 3≤M.mark w g t d x := by
  let f := M.mark w g t d
  have aux (z : Circle) (hz : f z<3) :
      d=3 ∧ f (z*M.a)=(f z+1)%3 ∧ f (z*M.bend)=(f z+2)%3 := by
    rcases ht z with h|h
    · exact ⟨h.1,h.2.2⟩
    exact (not_le.mpr hz h.1).elim
  by_contra! hn
  change f x < 3 at hn
  obtain ⟨hd',_,hy⟩ := aux x hn
  obtain ⟨he,ha⟩ := M.third_bend hr (hd.trans hd')
  have h₁ (n : ℕ) : f (x*M.a^n)=(f x+n)%3 := by
    induction n with
    | zero => rw [pow_zero,mul_one,add_zero,Nat.mod_eq_of_lt hn]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,(aux _ (show f (x*M.a^n)<3 by omega)).2.1]
      omega
  have h := h₁ M.F.r
  rcases ha with ha|ha
  · rw [ha] at h
    omega
  have hz := (aux (x*M.bend) (by omega)).2.2
  rw [ha,pow_two,← mul_assoc] at h
  omega

theorem stable (hr : M.rev=false) (hd : orderOf M.bend=d)
    (ht : ∀ x, M.route w g t d x) (x : Circle) :
    M.mark w g t d (x*M.a^(3*d))=M.mark w g t d x ∧
    t.value (M.mark w g t d x) = M.q w g (x*M.bend) false+1-M.q w g x false := by
  let f := M.mark w g t d
  have aux (z : Circle) :
      f (z*M.a)=t.next (f z) ∧ advance t (3*d) (f z)=f z ∧
      t.value (f z)=M.q w g (z*M.bend) false+1-M.q w g z false := by
    rcases ht z with h|h
    · exact (not_le.mpr h.2.1 (M.main_track w g t hr hd ht z)).elim
    exact h.2.2
  have step (n : ℕ) : f (x*M.a^n)=advance t n (f x) := by
    induction n with
    | zero => rw [pow_zero,mul_one,advance]
    | succ n ih => rw [pow_succ,← mul_assoc,(aux _).1,ih,advance]
  exact ⟨(step _).trans (aux x).2.1,(aux x).2.2⟩

theorem difference (hr : M.rev=false) (hd : orderOf M.bend=d)
    (ht : ∀ x, M.route w g t d x) (x : Circle) :
    (M.q w g (x*M.a^(3*d)*M.bend) false:ℂ)-M.q w g (x*M.a^(3*d)) false =
    (M.q w g (x*M.bend) false:ℂ)-M.q w g x false := by
  obtain ⟨hx,hy⟩ := M.stable w g t hr hd ht x
  have he := (M.stable w g t hr hd ht (x*M.a^(3*d))).2
  rw [hx,hy] at he
  rw [sub_eq_sub_iff_add_eq_add]
  norm_cast
  have h₁ := M.q_bound w g x false
  have h₂ := M.q_bound w g (x*M.a^(3*d)) false
  omega

end Hepta.Mirror.Hub

