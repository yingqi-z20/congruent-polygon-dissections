module
public import Hepta.Narrow42

@[expose] public section
noncomputable section
namespace Hepta.Q42

structure Step where
  rev : Bool
  angle : ℕ
  deriving DecidableEq, Repr

structure Run where
  pair : Step
  a : Step
  b : Step
  c : Step
  deriving DecidableEq, Repr

def Run.atIndex (w : Run) (i : Fin 5) : Step := ![⟨false,0⟩,w.pair,w.a,w.b,w.c] i

def runs : List Run := [
    ⟨⟨true,0⟩,⟨false,13⟩,⟨false,41⟩,⟨true,6⟩⟩,
    ⟨⟨true,0⟩,⟨false,13⟩,⟨true,36⟩,⟨false,41⟩⟩,
    ⟨⟨false,6⟩,⟨true,19⟩,⟨true,5⟩,⟨true,6⟩⟩,
    ⟨⟨true,0⟩,⟨false,15⟩,⟨true,34⟩,⟨false,1⟩⟩,
    ⟨⟨true,0⟩,⟨false,21⟩,⟨true,28⟩,⟨false,1⟩⟩,
    ⟨⟨false,12⟩,⟨false,40⟩,⟨true,1⟩,⟨true,6⟩⟩,
    ⟨⟨true,0⟩,⟨false,12⟩,⟨true,37⟩,⟨false,40⟩⟩,
    ⟨⟨true,0⟩,⟨false,28⟩,⟨true,37⟩,⟨false,30⟩⟩,
    ⟨⟨false,18⟩,⟨false,39⟩,⟨true,5⟩,⟨true,19⟩⟩,
    ⟨⟨false,6⟩,⟨false,41⟩,⟨true,0⟩,⟨false,13⟩⟩,
    ⟨⟨false,6⟩,⟨false,41⟩,⟨true,3⟩,⟨false,13⟩⟩,
    ⟨⟨true,0⟩,⟨false,6⟩,⟨false,41⟩,⟨false,13⟩⟩,
    ⟨⟨true,0⟩,⟨false,35⟩,⟨false,36⟩,⟨false,7⟩⟩,
    ⟨⟨false,6⟩,⟨false,41⟩,⟨true,0⟩,⟨false,34⟩⟩,
    ⟨⟨false,6⟩,⟨false,41⟩,⟨true,3⟩,⟨false,34⟩⟩,
    ⟨⟨true,0⟩,⟨false,6⟩,⟨false,41⟩,⟨false,34⟩⟩,
    ⟨⟨true,0⟩,⟨false,35⟩,⟨false,36⟩,⟨false,28⟩⟩,
    ⟨⟨true,0⟩,⟨false,8⟩,⟨false,1⟩,⟨false,15⟩⟩,
    ⟨⟨true,0⟩,⟨false,35⟩,⟨false,28⟩,⟨false,27⟩⟩,
    ⟨⟨true,0⟩,⟨false,13⟩,⟨false,41⟩,⟨false,21⟩⟩,
    ⟨⟨true,0⟩,⟨false,13⟩,⟨false,41⟩,⟨false,27⟩⟩,
    ⟨⟨false,6⟩,⟨false,27⟩,⟨true,1⟩,⟨false,28⟩⟩,
    ⟨⟨true,0⟩,⟨false,33⟩,⟨false,35⟩,⟨false,7⟩⟩,
    ⟨⟨false,12⟩,⟨false,40⟩,⟨true,0⟩,⟨false,26⟩⟩,
    ⟨⟨true,0⟩,⟨false,12⟩,⟨false,40⟩,⟨false,26⟩⟩,
    ⟨⟨true,0⟩,⟨false,28⟩,⟨false,30⟩,⟨false,14⟩⟩]

def minority (f : Bool) (i : Fin 5) := ![false,false,false,true,!f] i

def relative (f : Bool) (p i : Fin 5) := minority f p ^^ minority f i

def turnBy (p q : Fin 5) : Equiv.Perm (Fin 5) :=
  (Equiv.swap 1 (Equiv.swap 0 p q)).trans (Equiv.swap 0 p)

theorem turnBy_pair {p q : Fin 5} (h : p ≠ q) : turnBy p q 0 = p ∧ turnBy p q 1 = q := by
  have hn : 0 ≠ Equiv.swap 0 p q := by
    intro h'
    have he := congrArg (Equiv.swap 0 p) h'
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_self] at he
    exact h he
  simp [turnBy,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5) ≠ 1) hn]

def other (f : Bool) (w : Word) (p q : Fin 5) (l : ℕ) :=
  if relative f p q then 42 - w.atSlot q else l

def entry (f : Bool) (w : Word) (p q : Fin 5) (l : ℕ) (i : Fin 5) : Step :=
  ⟨relative f p i, (w.atSlot i +
    if relative f p i then other f w p q l else 42 - w.atSlot p) % 42⟩

def job (f : Bool) (w : Word) (p q : Fin 5) (l : ℕ) : Run :=
  let a := entry f w p q l ∘ turnBy p q
  ⟨a 1,a 2,a 3,a 4⟩

def ordered (f : Bool) (p q : Fin 5) : Prop :=
  if relative f p q then minority f p = false else p < q

def qualifies (f : Bool) (v : Type42) (p q : Fin 5) (l : Fin 6) : Prop :=
  ordered f p q ∧ v.k * (v.t + v.w.atSlot p) % 6 = v.k*l.val % 6 ∧
  (if relative f p q then (v.w.atSlot q + l.val) % 6 = 0
   else v.w.atSlot q % 6 = v.w.atSlot p % 6)

instance instDecidesOrder (f p q) : Decidable (ordered f p q) := by
  unfold ordered; split <;> infer_instance

instance instDecidesQualification (f v p q l) : Decidable (qualifies f v p q l) := by
  unfold qualifies
  split <;> infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked_runs : ∀ (f : Bool), ∀ v ∈ candidates f, ∀ p q l, qualifies f v p q l →
    job f v.w p q l ∈ runs := by
  decide +kernel

theorem Word.Small.bound {w : Word} (hs : w.Small) (i) : w.atSlot i < 42 := by
  fin_cases i
  · exact Nat.zero_lt_succ _
  · exact hs.1
  · exact hs.2.1
  · exact Nat.zero_lt_succ _
  · exact hs.2.2

theorem job_at {w : Word} (hs : w.Small) (f : Bool) {p q : Fin 5} (h : p ≠ q) (l i) :
    (job f w p q l).atIndex i = entry f w p q l (turnBy p q i) := by
  fin_cases i
  · change (⟨false,0⟩ : Step) = entry f w p q l (turnBy p q 0)
    rw [(turnBy_pair h).1]
    have hh := hs.bound p
    simp [entry,relative,show w.atSlot p + (42 - w.atSlot p) = 42 from by omega]
  all_goals rfl

end Hepta.Q42

