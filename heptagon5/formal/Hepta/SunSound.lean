module
public import Hepta.SunWorld

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace World
variable (A : World) {C : List Col} {H : List Row} {S : Test}

theorem result (p : Proof) (h : A.D.picked C) (a : Satisfies A.v H) (ht : p.check S C H) :
    ∃ t∈S.last, Target.trueAt A.v A.D t := by
  induction p generalizing C H with
  | deny u => exact (Gap.reject (combine a u) ht).elim
  | ban q k l m =>
    simp only [Proof.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact (A.avoid q ht.1.1 k (exact_angle a ht.1.2 ht.2)).elim
  | clash r s t k l m => exact (A.conflict h a ht).elim
  | arrive k l => exact A.arrived h a ht
  | pick r b u v w i j k =>
    simp only [Proof.check,Bool.and_eq_true] at ht
    rcases A.D.split _ (A.D.lit h r) b with he|he|he
    · exact i (h.add he) a ht.1.1
    · exact j (h.add he) a ht.1.2
    exact k (h.add he) a ht.2
  | cut r n u v w i j k =>
    simp only [Proof.check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases A.window _ (A.D.lit h r) n with he|he|he
    · exact i h (a.cons he) ht.1.1
    · exact j h (a.cons he) ht.1.2
    rcases ht.2 with hh|hh
    · exact (A.avoid _ hh n he).elim
    exact k h ((a.cons (bound_eq he).2).cons (bound_eq he).1) hh
  | arc k l r i j =>
    cases C with
    | nil => simp [Proof.check] at ht
    | cons u t =>
      simp only [Proof.check,Bool.and_eq_true] at ht
      obtain ⟨m,hm⟩ := A.fit u (h _ (List.mem_cons_self ..))
      rcases hm.split k with he|he
      · exact i h (a.cons he) ht.1
      exact j h (a.cons he) ht.2

theorem conclude (hs : Solved S) (hf : A.D.q S.first=1) (hh : Fits A.v S.first 0)
    (hp : ordered A.v) (hd : Satisfies A.v S.rows) :
    ∃ t∈S.last, Target.trueAt A.v A.D t := by
  obtain ⟨p,h⟩ := hs
  apply A.result p _ _ h
  · simpa [Lamps.picked] using hf
  apply Satisfies.cons _ hh.ends.1
  apply Satisfies.cons _ hh.ends.2
  intro r hr
  exact (List.mem_append.mp hr).elim (Mix.Play.initial hp r) (hd r)

end World
end Hepta.Sun

