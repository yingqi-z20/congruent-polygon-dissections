module
public import Hepta.Place84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

def sidePair (a b c : ℕ) : Bool := b == (a+28)%84 && c == (a+56)%84

def triTest (a b c : ℕ) : Bool := sidePair a b c || sidePair a c b

def Trio.zeroTest (w : Trio) (j : ℕ) :=
  let a := w.a*j%84
  let b := w.b*j%84
  let c := w.c*j%84
  triTest a b c || triTest 0 b c || ((b == 42 && (c == (a+28)%84 || c == (a+56)%84)) ||
     (c == 42 && (b == (a+28)%84 || b == (a+56)%84)))

namespace Job
def solos (r : Job) := r.singles.map (·+2)
def duoList (r : Job) := [r.doublet+2,r.doublet+4]
def firstList (r : Job) := if r.contact=0 then [] else [r.contact,r.contact+1]
def half (r : Job) := r.solos ++ r.firstList ++ r.duoList
def hits (r : Job) := r.half ++ r.half.map (Diagram.opp 84)
def exactTable (r : Job) :=
  (List.range 84).all fun j =>
    if r.hits.contains j then r.w.zeroTest j else r.w.det j != 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem verified : ∀ r ∈ jobs, r.exactTable=true := by decide +kernel
end Job

noncomputable section
variable {z : ℂ} (hz : IsPrimitiveRoot z 84)
include hz

theorem tri_value {a b c} (h : triTest a b c) : z^a+z^b+z^c=0 := by
  have ht : 1+z^28+z^56=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show z^28 ≠ 1 by rw [ne_eq,hz.pow_eq_one_iff_dvd];decide))
    linear_combination hz.pow_eq_one
  simp only [triTest,sidePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [pow_mod_eq hz.pow_eq_one,pow_add] <;>
    linear_combination z^a*ht

theorem one_power (a : ℕ) : z^a * conj (z^a)=1 := by
  rw [← inv_eq_conj (by rw [norm_pow,hz.norm'_eq_one (by decide),one_pow])]
  exact mul_inv_cancel₀ (pow_ne_zero _ (hz.ne_zero (by decide)))

theorem split_value {w : Trio} {j} (h : w.zeroTest j) :
    w.total z j * conj (w.total z j) = 1 := by
  have he : z^42 = -1 :=
    (sq_eq_one_iff.mp (show (z^42)^2=1 by rw [← pow_mul,hz.pow_eq_one])).resolve_left
      (by rw [hz.pow_eq_one_iff_dvd];decide)
  have hp (x) : (z^x)^j=z^(x*j%84) := by rw [pow_mod_eq hz.pow_eq_one,pow_mul]
  rw [Trio.total,hp,hp,hp]
  simp only [Trio.zeroTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|(⟨hb,hc⟩|⟨hc,hb⟩)
  · rw [add_assoc 1 _ _,add_assoc 1 _ _,tri_value hz h];simp
  · have ht := tri_value hz h
    rw [pow_zero] at ht
    rw [show 1+z^(w.a*j%84)+z^(w.b*j%84)+z^(w.c*j%84)=z^(w.a*j%84) by linear_combination ht]
    exact one_power hz _
  · have ht : ∃ e, z^(w.a*j%84)+z^(w.c*j%84)+z^e=0 := by
      rcases hc with h|h
      · exact ⟨(w.a*j%84+56)%84,tri_value hz (by simp [triTest,sidePair,h])⟩
      exact ⟨(w.a*j%84+28)%84,tri_value hz (by simp [triTest,sidePair,h])⟩
    obtain ⟨e,ht⟩ := ht
    rw [hb,he,show 1+z^(w.a*j%84)+(-1)+z^(w.c*j%84) = -z^e by linear_combination ht,
      map_neg,neg_mul_neg]
    exact one_power hz _
  have ht : ∃ e, z^(w.a*j%84)+z^(w.b*j%84)+z^e=0 := by
    rcases hb with h|h
    · exact ⟨(w.a*j%84+56)%84,tri_value hz (by simp [triTest,sidePair,h])⟩
    exact ⟨(w.a*j%84+28)%84,tri_value hz (by simp [triTest,sidePair,h])⟩
  obtain ⟨e,ht⟩ := ht
  rw [hc,he,show 1+z^(w.a*j%84)+z^(w.b*j%84)+(-1) = -z^e by linear_combination ht,
    map_neg,neg_mul_neg]
  exact one_power hz _

end
end Hepta.Q84

