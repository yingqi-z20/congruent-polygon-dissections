module

public import Poly.SectorPrune
public import Poly.SectorExact

@[expose] public section

/-! In case A there must be an increase in the number of actors.
It suffices to examine that transition and the following two.
Each of the two overlapping windows uses the same probe equations
as the original field, with duplicate probe locations dropped. -/
namespace Poly.Lift.Restrict.Check

def sample (corner : Bool) : List Counts :=
  if corner then [(0,0),(1,0),(1,1)] else [(0,0),(1,0),(0,1)]

theorem sample_mem (c : Bool) : ∀ p ∈ sample c, p ∈ probes 1 c := by
  cases c <;> simp [sample,probes]

def constraints (corner : Bool) (E : List Edge) : List (List Var) :=
  (sample corner).flatMap fun p => E.flatMap fun e =>
    bits.flatMap fun side => bits.map fun f => inputs 1 corner p side f e.1 e.2

def window (e f : Edge) : Bool :=
  feasible (constraints true [e,f]) && feasible (constraints false [e,f])

def permitted (e f g : Edge) : Bool :=
  (e.1 == firstA) && (f.2 == lastA) && (g.2 == firstA) &&
    bits.any fun a => bits.any fun b => e.2 == middleA a b

def rises (E : List Edge) := E.filter fun e => decide (e.1.length < e.2.length)

def inspect (E : List Edge) (e : Edge) : Bool :=
  E.all fun f => !(link e f && window e f) ||
    E.all fun g => !(link f g && window f g) || permitted e f g

def verifies (L : List Counts) : Bool :=
  let E := edges .A L
  (rises E).all (inspect E)

variable {D : Field} {r α : ℝ} {L : List Counts}

theorem window_ok (hf : Fits .A D) (i : ℕ) :
    window (transition D i) (transition D (i+1)) = true := by
  have h (c : Bool) : feasible (constraints c [transition D i,transition D (i+1)]) = true := by
    obtain ⟨x,hx⟩ := hf c
    apply feasible_ok (x := x)
    intro row hr
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨e,hm,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨side,_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr
    rw [List.mem_cons,List.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact hx i p (sample_mem c p hp) side f
    · exact hx (i+1) p (sample_mem c p hp) side f
  rw [window,h,h,Bool.true_and]

theorem inspect_ok (hf : Fits .A D) (hc : Periodic D) (hs : ∀ i, D i ∈ states .A)
    (hl : ∀ i, line (D i) (D (i+1)) ∈ L) (hv : verifies L = true)
    (i : ℕ) (hi : (D i).length < (D (i+1)).length) : Survives .A D := by
  have hm := edge_mem hc hs hl
  have hj (j : ℕ) : link (transition D j) (transition D (j+1)) = true := beq_self_eq_true _
  have he : transition D i ∈ rises (edges .A L) :=
    List.mem_filter.mpr ⟨hm i,decide_eq_true hi⟩
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hv _ he) _ (hm (i+1))
  rw [hj,window_ok hf,Bool.true_and,Bool.not_true,Bool.false_or] at hh
  have hf' := List.all_eq_true.mp hh _ (hm (i+1+1))
  rw [hj,window_ok hf,Bool.true_and,Bool.not_true,Bool.false_or] at hf'
  simp only [permitted,transition,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hf'
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,a,_,b,_,hm⟩ := hf'
  exact ⟨rfl,a,b,i,i+1,i+1+1,ha,hm,hm,hb,hb,hc⟩

end Poly.Lift.Restrict.Check
