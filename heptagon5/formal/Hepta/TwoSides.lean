module
public import Hepta.Separate21

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Num
variable {F} {n : ℕ}

structure Side (F : Frame) where
  b : Bool
  x : Fin 3
  y : Fin 3
  z : Fin 3
  xy : x ≠ y
  first : (univ.filter fun i => (F.P i).rev=b) = {x,y}
  last : (univ.filter fun i => (F.P i).rev=(!b)) = {z}

theorem side (F : Frame) (h : ¬F.unified) : Nonempty (Side F) := by
  have hs := F.sizes
  rw [F.common_iff] at h
  have e : ∃ b, F.count b=2 ∧ F.count (!b)=1 := by
    by_cases ht : F.count false=2
    · exact ⟨false,ht,by change F.count true=1;omega⟩
    exact ⟨true,by omega,by change F.count false=1;omega⟩
  obtain ⟨b,hb,hb'⟩ := e
  obtain ⟨x,y,he,hxy⟩ := card_eq_two.mp hb
  obtain ⟨z,hz⟩ := card_eq_one.mp hb'
  exact ⟨b,x,y,z,he,hxy,hz⟩

namespace Side
variable (p : Side F)

theorem split (i : Fin 3) :
    ((F.P i).rev=p.b ↔ i=p.x ∨ i=p.y) ∧ ((F.P i).rev=(!p.b) ↔ i=p.z) := by
  have h := congrArg (fun s : Finset (Fin 3) => i ∈ s) p.first
  have h' := congrArg (fun s : Finset (Fin 3) => i ∈ s) p.last
  simpa using And.intro h h'

theorem cover (i) : i=p.x ∨ i=p.y ∨ i=p.z := by
  rw [← or_assoc,← (p.split i).1,← (p.split i).2]
  cases (F.P i).rev <;> cases p.b <;> decide

theorem three : (part F.g p.b).card = 3 := by
  rw [F.pop,count,p.first]
  simp [p.xy]

theorem pair (j) : F.component j p.b = (F.u p.x:ℂ)^j + (F.u p.y:ℂ)^j := by
  rw [component,← sum_filter,p.first]
  simp [p.xy]

theorem single (j) : F.component j (!p.b) = (F.u p.z:ℂ)^j := by
  rw [component,← sum_filter,p.last,sum_singleton]

theorem match_iff : F.D.agrees j ↔ (F.u p.x:ℂ)^j + (F.u p.y:ℂ)^j = (F.u p.z:ℂ)^j := by
  rw [F.eq_parts,← p.pair,← p.single]
  cases p.b
  · rfl
  exact eq_comm

theorem sing (h : F.D.Sing j) :
    bal ((F.u p.x:ℂ)^j + (F.u p.y:ℂ)^j) ((F.u p.z:ℂ)^j) := by
  rw [← p.pair,← p.single]
  cases p.b
  · exact F.singular.mp h
  exact Eq.symm (F.singular.mp h)

theorem no_minus (h : F.D.Sing j) : (F.u p.z:ℂ)^j ≠ -1 := by
  intro e
  have he := F.parts j (!p.b)
  rw [p.single,e,add_neg_cancel] at he
  cases hb : p.b <;> rw [hb] at he
  · exact F.pivot h (by simpa using he)
  have hw : F.D.sumAt j false=0 := he
  have hz := (F.D.sing_iff j).mp h
  rw [hw,zero_mul,eq_comm,mul_eq_zero] at hz
  exact F.pivot h (by rcases hz with z|z;exact z;simpa using z)

theorem period_test (hx : (F.u p.x:ℂ)^j=1) (hy : (F.u p.y:ℂ)^j=1)
    (hz : (F.u p.z:ℂ)^j=1) : F.m ∣ j := by
  apply F.period_iff.mpr
  intro i
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_one]
  rcases p.cover i with rfl|rfl|rfl <;> assumption

end Side
end Hepta.Mirror.Frame

