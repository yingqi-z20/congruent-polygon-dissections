module

public import Poly.SectorSelect

@[expose] public section

/-! Local pruning of periodic paths. A node with no legal predecessor
or successor cannot occur. A fixed number of rounds always gives a
sound necessary test, even if the list has not stabilized. -/
namespace Poly.Lift.Restrict.Check

def Periodic {α : Type} (X : ℕ → α) := ∃ n : ℕ, 0 < n ∧ ∀ j, X (j+n) = X j

def trim {α : Type} (ok : α → α → Bool) (S : List α) : ℕ → List α
  | 0 => S
  | n+1 =>
    let E := trim ok S n
    E.filter fun x => E.any (ok x) && E.any fun y => ok y x

theorem trim_mem {α : Type} {ok : α → α → Bool} {S : List α} {X : ℕ → α}
    (hp : Periodic X) (hs : ∀ i, X i ∈ S) (ho : ∀ i, ok (X i) (X (i+1)) = true)
    (n : ℕ) : ∀ i, X i ∈ trim ok S n := by
  obtain ⟨r,hr,hp⟩ := hp
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro i
    rw [trim,List.mem_filter,Bool.and_eq_true,List.any_eq_true,List.any_eq_true]
    refine ⟨ih i,⟨_,ih (i+1),ho i⟩,_,ih (i+r-1),?_⟩
    have he := ho (i+r-1)
    rwa [show i+r-1+1 = i+r by omega,hp] at he

def forms (K : Kind) : List (List Counts) :=
  ((crosses K).map fun c => (lines K).filter (belongs c)).eraseDups

def next (L : List Counts) (p q : Counts) : Bool := L.contains (join p q)

def active (K : Kind) (L : List Counts) : List State :=
  let C := trim (next L) (classes K) 5
  (states K).filter fun x => C.contains (counts x)

def edges (K : Kind) (L : List Counts) : List Edge :=
  let V := active K L
  V.flatMap fun x => (V.filter fun y => L.contains (line x y)).map (Prod.mk x)

def link (x y : Edge) : Bool := x.2 == y.1

def transition (D : Field) (i : ℕ) : Edge := (D i,D (i+1))

variable {K : Kind} {D : Field} {r α : ℝ} {L : List Counts}

theorem find_form (hp : Parameter D r α) (he : Extra K r) (hs : ∀ i, D i ∈ states K) :
    ∃ L ∈ forms K, ∀ i, line (D i) (D (i+1)) ∈ L := by
  obtain ⟨c,hc,hh⟩ := candidate hp he hs
  refine ⟨(lines K).filter (belongs c),?_,fun i => ?_⟩
  · rw [forms,List.mem_eraseDups]
    exact List.mem_map.mpr ⟨_,hc,rfl⟩
  · exact List.mem_filter.mpr ⟨mem_lines (hs i) (hs (i+1)),hh i⟩

theorem edge_mem (hp : Periodic D) (hs : ∀ i, D i ∈ states K)
    (hl : ∀ i, line (D i) (D (i+1)) ∈ L) (i : ℕ) : transition D i ∈ edges K L := by
  have h₁ : Periodic (fun j => counts (D j)) := by
    obtain ⟨n,hn,hh⟩ := hp
    exact ⟨n,hn,fun j => congrArg counts (hh j)⟩
  have h₂ := trim_mem (ok := next L) h₁ (fun j => mem_classes (hs j))
    (fun j => List.contains_iff_mem.mpr (hl j)) 5
  have h₃ (j : ℕ) : D j ∈ active K L := List.mem_filter.mpr
    ⟨hs j,List.contains_iff_mem.mpr (h₂ j)⟩
  exact List.mem_flatMap.mpr ⟨_,h₃ i,List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨h₃ (i+1),List.contains_iff_mem.mpr (hl i)⟩,rfl⟩⟩

end Poly.Lift.Restrict.Check
