module
public import Hepta.RailOrbit
public import Hepta.BandShift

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

def node (d : ℕ) (x : Circle) := Rail.join d (M.cord w g x)

def mark (t : Table) (d : ℕ) (x : Circle) := t.tag (M.node w g d x)

def route (d : ℕ) (x : Circle) :=
  let a := M.mark w g t d x
  let b := M.mark w g t d (x*M.a)
  (d=3 ∧ a<3 ∧ b=(a+1)%3 ∧ M.mark w g t d (x*M.bend)=(a+2)%3) ∨
   (3≤a ∧ 3≤b ∧ b=t.next a ∧ advance t (3*d) a=a ∧
    t.value a=M.q w g (x*M.bend) false+1-M.q w g x false)

theorem paths (hr : M.rev=false) (hd : orderOf M.bend=d) (hp : 0<d)
    (ht : Sound d t) : ∀ x, M.route w g t d x := by
  let f (x : Circle) := t.rank (M.node w g d x)
  have aux (x : Circle) : f x < f (x*M.a) ∨
      (f (x*M.a)=f x ∧ M.route w g t d x) := by
    have he := ht (M.lane w g x) (fun i _ => M.choices w g hr x i)
    unfold valid at he
    rw [M.before w g hd hp,M.after w g hd,M.across w g hd] at he
    have h₀ : (M.lane w g x 0).m=M.q w g x false := by simp [lane]
    have h₁ : (M.lane w g x 1).m=M.q w g (x*M.bend) false := by simp [lane]
    rw [h₀,h₁] at he
    exact he
  have mono (x : Circle) (n : ℕ) : f x≤f (x*M.a^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      refine ih.trans ?_
      rcases aux (x*M.a^n) with h|h
      · exact h.le
      exact h.1.ge
  intro x
  rcases aux x with h|h
  · have he := mono (x*M.a) (M.h-1)
    rw [mul_assoc,mul_comm M.a,pow_sub_one_mul (show M.h≠0 from M.F.hpos.ne'),M.roots.1,mul_one] at he
    exact (not_le.mpr h he).elim
  exact h.2

end Hepta.Mirror.Hub

