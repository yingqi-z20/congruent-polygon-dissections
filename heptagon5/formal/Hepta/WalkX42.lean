module
public import Hepta.ChooseX42

@[expose] public section
namespace Hepta.X42

variable {F : Type} [Field F]

def times (s : F) (v : V4 F) : V4 F := ⟨s*v.x,s*v.y,s*v.z,s*v.t⟩

theorem step_times (r : Row F) (s : F) (v : V4 F) :
    step r (times s v) = times s (step r v) := by
  simp only [step,times]
  congr 1 <;> ring

theorem times_times (s t : F) (v : V4 F) :
    times s (times t v) = times (s*t) v := by simp only [times,mul_assoc]

theorem times_zero {s : F} {v : V4 F} (hs : s ≠ 0) (he : times s v = ⟨0,0,0,0⟩) :
    v = ⟨0,0,0,0⟩ := by
  cases v
  simp [times,hs] at he ⊢
  exact he

def Walk (w : Six E) (p q h : E) (X Y : ℕ → K) : Prop :=
  (∀ j, X (j+6) = X j) ∧ (∀ j, Y (j+6) = Y j) ∧ ∀ j,
    let l := line w h j p q
    X j + l.A*X (j+1) + l.B*Y j + l.C*Y (j+3) = 0 ∧
    Y j + l.U*Y (j+5) + l.D*X j + l.E*X (j+3) = 0

def state (X Y : ℕ → K) (j : ℕ) : V4 K := ⟨X j,X (j+3),Y (j+5),Y (j+2)⟩

namespace Walk
variable {w : Six E} {p q h : E} {X Y : ℕ → K} (u : Walk w p q h X Y)
include u

theorem move (j : ℕ) :
    step (row w h j p q) (state X Y j) =
      times (scale (row w h j p q)) (state X Y (j+1)) := by
  let r := row w h j p q
  have a : X j + r.p.A*X (j+1) + r.p.B*Y j + r.p.C*Y (j+3) = 0 := (u.2.2 j).1
  have b : Y j + r.p.U*Y (j+5) + r.p.D*X j + r.p.E*X (j+3) = 0 := (u.2.2 j).2
  have c : X (j+3) + r.q.A*X (j+4) + r.q.B*Y (j+3) + r.q.C*Y j = 0 := by
    rw [← u.2.1 j]; exact (u.2.2 (j+3)).1
  have d : Y (j+3) + r.q.U*Y (j+2) + r.q.D*X (j+3) + r.q.E*X j = 0 := by
    rw [← u.1 j,← u.2.1 (j+2)]; exact (u.2.2 (j+3)).2
  change step r _ = times (scale r) _
  simp only [step,times,state,scale,Nat.add_assoc,show 1+5 = (6:ℕ) by rfl,
    show 1+2 = (3:ℕ) by rfl,show 1+3 = (4:ℕ) by rfl,u.2.1]
  congr 1
  · linear_combination r.q.A * (r.p.B*b+r.p.C*d-a)
  · linear_combination r.p.A * (r.q.B*d+r.q.C*b-c)
  · linear_combination -(r.p.A*r.q.A)*b
  · linear_combination -(r.p.A*r.q.A)*d

theorem end_eq : col (row w h 0 p q) (row w h 1 p q) (row w h 2 p q) (state X Y 0) =
    ⟨0,0,0⟩ := by
  rw [col,u.move,step_times,u.move,times_times,step_times,u.move,times_times]
  simp only [diff,times,state,zero_add,show 0+1+1+1+3 = (6:ℕ) by rfl,
    show 0+1+1+1+5 = (2+6:ℕ) by rfl,show 0+1+1+1+2 = (5:ℕ) by rfl,
    show 0+1+1+1 = (3:ℕ) by rfl,u.1,u.2.1]
  congr 1 <;> ring

theorem zero (hg : good w p q) (he : Y 2-4*X 0-5*X 3-6*Y 5 = 0) :
    ∀ j, X j = 0 ∧ Y j = 0 := by
  have hz (j : ℕ) : state X Y j = ⟨0,0,0,0⟩ := by
    induction j with
    | zero => exact unique (hg h) u.end_eq he
    | succ j ih =>
      have hn : scale (row w h j p q) ≠ 0 := mul_ne_zero (pair_ne _ _) (pair_ne _ _)
      apply times_zero hn
      rw [← u.move,ih]
      simp [step]
  intro j
  have hy := congrArg V4.z (hz (j+1))
  change Y (j+6) = 0 at hy
  rw [u.2.1] at hy
  exact ⟨congrArg V4.x (hz j),hy⟩

end Walk
end Hepta.X42
