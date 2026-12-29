module
public import Hepta.Strip

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


/-- One Boolean variable denotes inclusion in the prototype, after a symmetry
and optionally one inverse placement. -/
structure Key where
  r : Step
  label : Option (Fin 5)

def Key.center (e : Step) : Key := ⟨e,none⟩
def Key.atSlot (s : Spec) (e : Step) (i : Fin 5) : Key :=
  if (s.line.slot i).isEmpty && (s.rot i).stable then
    .center ((s.rot i).back.chain e)
  else ⟨e,some i⟩

def Key.bit (k : Key) (b : Bool) : ℕ :=
  24*k.r.angle + 4*(match k.label with | none => 0 | some i => i.val+1)
    + 2*(if k.r.rev then 1 else 0) + (if b then 1 else 0)

theorem Key.injective {k j : Key} {a b : Bool} (h : k.bit a = j.bit b) : k = j ∧ a = b := by
  rcases k with ⟨⟨u,n⟩,i⟩
  rcases j with ⟨⟨v,m⟩,l⟩
  have hu : (match i with | none => 0 | some x => x.val+1) < 6 := by cases i <;> simp; omega
  have hv : (match l with | none => 0 | some x => x.val+1) < 6 := by cases l <;> simp; omega
  simp only [Key.bit] at h
  have hab : a=b := by cases a <;> cases b <;> simp_all only [↓reduceIte,Bool.false_eq_true] <;> omega
  have huv : u=v := by cases u <;> cases v <;> simp_all only [↓reduceIte,Bool.false_eq_true] <;> omega
  rw [hab,huv] at h
  have hnm : n=m := by omega
  have hil : i=l := by cases i <;> cases l <;> simp_all only [Option.some.injEq] <;> omega
  rw [hab,huv,hnm,hil]
  exact ⟨rfl,rfl⟩

def ban (m : ℕ) (k : Key) (b : Bool) := m ||| (2 ^ (k.bit b))

def Allow (v : Key → Bool) (m : ℕ) : Prop := ∀ k : Key, m.testBit (k.bit (v k)) = false

theorem Allow.more {v : Key → Bool} {m : ℕ} {k : Key} {b : Bool} (hm : Allow v m)
    (hb : v k ≠ b) : Allow v (ban m k b) := by
  intro j
  rw [ban,Nat.testBit_or,hm j,Nat.testBit_two_pow]
  simp [show k.bit b ≠ j.bit (v j) from fun h =>
    hb ((congrArg v (Key.injective h).1).trans (Key.injective h).2.symm)]

def Ballots (s : Spec) (v : Key → Bool) : Prop :=
  ∀ e : Step, e.stable → ∃ i : Fin 5, ∀ j, v (Key.atSlot s e j) = decide (j=i)

def conflict (m : ℕ) (s : Spec) (e : Step) (i : Fin 5) : Bool :=
  (List.finRange 5).any fun j => m.testBit ((Key.atSlot s e j).bit (decide (j=i)))

def reveal (m : ℕ) (s : Spec) (e : Step) (i : Fin 5) : ℕ :=
  (List.finRange 5).foldl (fun x j => ban x (Key.atSlot s e j) (decide (j≠i))) m

theorem Allow.choice {v : Key → Bool} {m : ℕ} {s : Spec} {e : Step} {i : Fin 5} (hm : Allow v m)
    (hi : ∀ j, v (Key.atSlot s e j) = decide (j=i)) :
    conflict m s e i = false ∧ Allow v (reveal m s e i) := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hc
    obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hc
    rw [← hi,hm _] at hj
    contradiction
  · unfold reveal
    generalize List.finRange 5 = l
    induction l generalizing m with
    | nil => exact hm
    | cons j l ih =>
      apply ih
      apply hm.more
      rw [hi]
      simp

/-- At each selected image of the seed one of the five labels has to win. -/
inductive Vote where
  | void
  | caseOf (e : Step) (next : Fin 5 → Vote)

def Vote.check (s : Spec) : Vote → ℕ → Bool
  | .void,_ => false
  | .caseOf e next,m => e.stable && (List.finRange 5).all fun i =>
      conflict m s e i || (next i).check s (reveal m s e i)

theorem Vote.refute {v : Key → Bool} {m : ℕ} {s : Spec}
    (vc : Ballots s v) (hm : Allow v m) (tree : Vote) (ok : tree.check s m) : False := by
  induction tree generalizing m with
  | void => contradiction
  | caseOf e next ih =>
    rw [check,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨i,hi⟩ := vc e ok.1
    obtain ⟨hc,hr⟩ := hm.choice hi
    have h := ok.2 i (by simp)
    rw [hc,Bool.false_or] at h
    exact ih i hr h

end Hepta.Q42

