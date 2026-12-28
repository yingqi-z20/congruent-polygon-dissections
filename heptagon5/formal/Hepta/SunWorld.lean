module
public import Hepta.SunCert

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


structure World where
  v : Params
  D : Lamps
  avoid : ∀ p : Site, forbidden profile p → ∀ k : ℤ, coord v p ≠ k
  same : ∀ p q : Site, ∀ k : ℤ, coord v (diff p q)=k →
    ∀ b i, D.q (supply p b i)=D.q (supply q b i)
  window : ∀ p : Site, D.occ p=1 → ∀ k : ℤ,
    (lower win p k).ok v ∨ (upper win p k).ok v ∨ coord v p=k
  fit : ∀ a : Col, D.q a=1 → ∃ n : ℤ, Fits v a n

def Target.trueAt (v : Params) (D : Lamps) (u : Target) := Satisfies v u.rows ∧ D.picked u.need

namespace World
variable (A : World) {C : List Col} {H : List Row}

theorem apart (u w : Col) (hu : A.D.q u=1) (hw : A.D.q w=1)
    (i j : ℕ) (hi : i<3) (hj : j<3) (hn : i≠j) (hb : tag u i=tag w j) (k : ℤ) :
    coord A.v (diff (u.arm i) (w.arm j))≠k := by
  intro he
  let p := u.arm i
  have ha := A.D.cap p
  have hf := A.D.law p (tag u i)
  have h₀ : A.D.q (supply p (tag u i) i)=1 := by unfold p;rw [home u hi,hu]
  have h₁ : A.D.q (supply p (tag u i) j)=1 := by
    unfold p
    rw [A.same _ _ k he,hb,home w hj,hw]
  interval_cases i <;> interval_cases j <;> omega

theorem conflict (h : A.D.picked C) (a : Satisfies A.v H) {r s t : ℕ} {k : ℤ} {l m : SumCode}
    (he : Sun.clash C H r s t k l m) : False := by
  unfold Sun.clash at he
  split at he
  next u v hu hv =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨hb,hs⟩,ht⟩,hn⟩,hh⟩
    have hx := h u (List.mem_of_getElem? hu)
    have hy := h v (List.mem_of_getElem? hv)
    rcases hh with he|⟨he,hf⟩
    · exact A.D.separate u v hx hy s t hs ht hn hb he
    exact A.apart u v hx hy s t hs ht hn hb k (exact_angle a he hf)
  contradiction

theorem arrived {S : Test} (h : A.D.picked C) (a : Satisfies A.v H)
    {k : ℕ} {l : List SumCode} (ht : Sun.arrive S C H k l) :
    ∃ t∈S.last, Target.trueAt A.v A.D t := by
  unfold Sun.arrive at ht
  split at ht
  next v hv =>
    rw [Bool.and_eq_true,List.all_eq_true] at ht
    exact ⟨v,List.mem_of_getElem? hv,several a ht.2,fun u hu => h _ (of_decide_eq_true (ht.1 u hu))⟩
  contradiction

end World
end Hepta.Sun

