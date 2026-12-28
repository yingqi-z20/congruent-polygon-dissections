module
public import Hepta.Top84
public import Hepta.FireAny

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror Finset
noncomputable section

namespace Placement84
variable {G : Mirror.Frame} {z : ℂ} {r : Job} (h : Placement84 G z r)

def T (i : Fin 3) := G.t (h.index i)

def x : Fin 6 → ℂ := ![h.T 0,h.T 1,h.T 2,conj (h.T 0),conj (h.T 1),conj (h.T 2)]

theorem nonzero : h.x ≠ 0 := by
  intro e
  have ht (i) : h.T i = 0 := by
    fin_cases i
    exact congrFun e 0
    exact congrFun e 1
    exact congrFun e 2
  apply Frame.common_direct (F:=G) (C:=0) (A:=0) _ h.dir.uniform (map_zero _).symm
  intro i
  obtain ⟨j,rfl⟩ := h.index.surjective i
  rw [mul_zero,zero_add]
  exact ht j

theorem panel (j p q : ℕ) :
    G.D.panel j p q = ⟨Frame.gate p q +
      ∑ i : Fin 3, (z^r.w.val i)^j*h.T i^p*conj (h.T i)^q, Frame.gate p q⟩ := by
  rw [G.plain]
  simp only [Frame.slice,h.dir _,↓reduceIte,Bool.false_eq_true,sum_const_zero,map_zero,add_zero]
  congr 2
  rw [← Equiv.sum_comp h.index]
  simp_rw [h.value]
  rfl

include h
theorem base (j) : G.D.base j=⟨r.w.total z j,1⟩ := by
  rw [Diagram.base,h.panel]
  simp [Frame.gate,Fin.sum_univ_three,Trio.total,Trio.val,add_assoc]

theorem pivot (j) : (G.D.base j).b ≠ 0 := by rw [h.base];exact one_ne_zero

theorem sharp (hr : r ∈ jobs) {j} (hj : j<84) :
    (G.D.base j).det = 0 ↔ j ∈ r.hits := by
  have he := List.all_eq_true.mp (Job.verified r hr) j (List.mem_range.mpr hj)
  rw [h.base,Panel.det,map_one,mul_one]
  by_cases hi : j ∈ r.hits
  · simp [hi] at he
    exact iff_of_true (sub_eq_zero.mpr (split_value h.prim he)) hi
  simp [hi] at he
  exact iff_of_false (fun hu => he (Trio.hit h.prim _ (sub_eq_zero.mp hu))) hi

theorem lower (hr : r ∈ jobs) {n : ℕ} (ho : G.D.Observe r.half n) : 8 ≤ n := by
  have h' := ho.double
  have hc := h'.lower G.realizes G.L.seven_dvd_order G.axis (by
    intro i hi
    refine ⟨h.pivot _,i.val,?_,Nat.mod_eq_of_lt i.isLt⟩
    rw [congrArg Diagram.opp h.size]
    exact (h.sharp hr (by have := i.isLt;have := h.size;omega)).mp hi)
  have := G.min_groups
  change 4*groups G.m ≤ _ at hc
  omega

end Placement84
end
end Hepta.Q84

