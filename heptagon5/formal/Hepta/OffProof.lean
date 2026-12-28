module
public import Hepta.OffTree

@[expose] public section
namespace Hepta.Offset


open Bits

variable {s : Path → Row} {free : Path → ℕ → Prop} (w : World s free)
variable {p : Path} {v : Effect}

theorem Holds.add (h : Holds s free p v) {o : Note} (he : Agrees s free ⟨p,o⟩) :
    Holds s free p (v.see o) := by
  cases o with
  | polygon k t =>
    rw [Effect.see]
    split
    · rename_i hk
      exact ⟨h.1.and (Sees.marked h.1.1 (beq_iff_eq.mpr (he hk))),h.2⟩
    · exact h
  | center k j minus r side =>
    rw [Effect.see]
    split
    · refine ⟨h.1,fun i hi => ?_⟩
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
      rcases hi with ha|ha
      · exact h.2 i ha
      · subst i; exact he
    · exact h

include w

theorem Holds.final (h : Holds s free p v) : Sees (s p) v.finish := by
  rw [Effect.finish]
  split
  · exact h.1
  apply h.1.and
  apply Sees.marked h.1.1
  rw [compatible,List.all_eq_true]
  intro i hi
  have hl : i<3 := by simp at hi;omega
  rw [Bool.or_eq_true,beq_iff_eq]
  by_cases hn : ((s p).atK i).q=((s p).atK i).r
  · exact .inl hn
  obtain ⟨k,hk,hne,ha⟩ := w.support p i hl hn
  have he : v.denied.testBit k=false := Bool.eq_false_iff.mpr (fun h' => h.2 k h' ha)
  exact .inr (List.any_eq_true.mpr ⟨k,by simp;omega,by simp [he,Ne.symm hne]⟩)

theorem Proof.correct (t : Proof) (h : ∀ q ∈ t.facts p, Agrees s free q) :
    Holds s free p t.infer := by
  induction t generalizing p with
  | stop => exact ⟨Sees.every (w.member p),by simp [Proof.infer,Effect.empty]⟩
  | see o t ih =>
    rw [Proof.facts,List.forall_mem_cons] at h
    exact (ih h.2).add h.1
  | visit e child rest hc hr =>
    rw [Proof.facts,List.forall_mem_append] at h
    have hl := hr h.2
    rw [Proof.infer,Effect.visit]
    split
    · rename_i hk
      obtain ⟨b,hb⟩ := w.linked p e hk
      exact ⟨hl.1.and (Edge.send hl.1.1 ((hc h.1).final w) hb),hl.2⟩
    exact hl

theorem Script.sound {a : Script} (ha : a.check) (hv : ∀ o∈a.queries, Agrees s free o) :
    False := by
  have h := (a.proof.correct w hv).final w
  rw [check] at ha
  dsimp only at ha
  split at ha
  · rename_i hi
    have hh : a.path=[] := by simpa using hi
    have he : Sees (s a.path) (require 0 true) := by
      rw [hh]
      exact Sees.marked (w.member _) (beq_iff_eq.mpr w.seed)
    exact (h.and he).ne (beq_iff_eq.mp ha)
  exact h.ne (beq_iff_eq.mp ha)

end Hepta.Offset
