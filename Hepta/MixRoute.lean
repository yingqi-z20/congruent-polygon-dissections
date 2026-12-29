module
public import Hepta.MixLamps

@[expose] public section
noncomputable section
namespace Hepta.Mix.Play
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


/-- Pure occupancy propagation for a prescribed set of empty sites. -/
inductive Route where
  | done
  | empty (r : ℕ)
  | clash (r s t : ℕ)
  | next (r : ℕ) (b : Bool) (v w u : Route)

def bump (C : List Col) (r s t : ℕ) : Bool :=
  match C[0]?,C[r]? with
  | some u,some v => tag u s==tag v t && s<3 && t<3 && s != t && decide (u.arm s=v.arm t)
  | _,_ => false

def Route.check (holes : List Site) (want : List Col) : Route → List Col → Bool
  | .done,C => want.all (fun u => u∈C)
  | .empty r,C => decide (refer C r∈holes)
  | .clash r s t,C => bump C r s t
  | .next r b v w u,C =>
    let p := refer C r
    v.check holes want (supply p b 0::C) && w.check holes want (supply p b 1::C) &&
    u.check holes want (supply p b 2::C)

namespace Lamps
variable (D : Lamps) {C : List Col} {holes : List Site} {want : List Col}

def picked (C : List Col) := ∀ u∈C, D.q u=1

theorem picked.add {D : Lamps} {u} (h : D.picked C) (hu : D.q u=1) : D.picked (u::C) :=
  List.forall_mem_cons.mpr ⟨hu,h⟩

theorem lit (h : D.picked C) (r : ℕ) : D.occ (refer C r)=1 := by
  unfold refer
  split
  · exact D.root
  cases he : C[(r-1)/3]? with
  | none => exact D.root
  | some u => exact D.follows u (h _ (List.mem_of_getElem? he)) _ (by omega)

theorem bumped (h : D.picked C) {r s t : ℕ} (he : bump C r s t) : False := by
  unfold bump at he
  split at he
  · rename_i u v hu hv
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at he
    rcases he with ⟨⟨⟨⟨hb,hs⟩,ht⟩,hn⟩,hh⟩
    exact D.separate u v (h _ (List.mem_of_getElem? hu)) (h _ (List.mem_of_getElem? hv))
      s t hs ht hn hb hh
  contradiction

theorem force (t : Route) (h : D.picked C) (hh : ∀ p∈holes, D.occ p≠1)
    (ht : t.check holes want C) : D.picked want := by
  induction t generalizing C with
  | done =>
    simp only [Route.check,List.all_eq_true,decide_eq_true_eq] at ht
    exact fun u hu => h u (ht _ hu)
  | empty r => exact False.elim (hh _ (of_decide_eq_true ht) (D.lit h r))
  | clash r s t => exact False.elim (D.bumped h ht)
  | next r b x y z ix iy iz =>
    simp only [Route.check,Bool.and_eq_true] at ht
    rcases D.split _ (D.lit h r) b with hw|hw|hw
    · exact ix (h.add hw) ht.1.1
    · exact iy (h.add hw) ht.1.2
    exact iz (h.add hw) ht.2

end Lamps
end Hepta.Mix.Play

