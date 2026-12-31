module

public import Poly.OctBoundaryRows
public import Poly.OctBoundaryCenter

@[expose] public section

/-! Each strip carries exactly its central involution as defect. Its sign
is immaterial since the involution is self-inverse, and the number of
strips of each sweep direction is even. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} {G : Type} [Group G]
  (O : OddData D) (g : Dir → G)

theorem compose {x y z a b : G} {u v : C G}
    (h : x * a = out u * y) (h' : y * b = out v * z) :
    x * (a*b) = out (u+v) * z := by
  rw [← mul_assoc,h,mul_assoc,h',out_add,mul_assoc]

variable {F : ℂ → G} {W : Dir → ℂ → C G}

theorem along_trace (s : Fin k) (v : ℕ → ℂ) (h : ∀ l : Fin m,
    F (v l.val) * O.leg g s l = out (legInc R W s v l) * F (v (l.val+1))) :
    F (v 0) * runTo O g s m = out (∑ l, legInc R W s v l) * F (v m) := by
  let val (n : ℕ) := if hn : n < m then legInc R W s v ⟨n,hn⟩ else 0
  have he (n : ℕ) (hn : n ≤ m) :
      F (v 0) * runTo O g s n = out (∑ l ∈ Finset.range n, val l) * F (v n) := by
    induction n with
    | zero => simp [run_zero]
    | succ n ih =>
      let l : Fin m := ⟨n,hn⟩
      rw [Finset.sum_range_succ,show val n = legInc R W s v l from
        dite_eq_left (show n < m from hn),run_next O g s l]
      exact compose (ih (by omega)) (h l)
  have e := he m le_rfl
  rw [← Fin.sum_univ_eq_sum_range] at e
  simpa only [val,dite_eq_left (Fin.isLt _)] using e

theorem strip_defect (z : Dir → G) (h : Relations g z O.word)
    (E : Edges R (Defect D g F W)) (s : Fin k) :
    out (stripInc R W s) = z (R.axis s) := by
  have left := along_trace O g (F := F) (W := W) s (R.vertex s) (fun l => by
    have h' := E.left s l
    rw [Defect,step_leg O] at h'
    exact h')
  have right := along_trace O g (F := F) (W := W) s (upper R s) (fun l => by
    have h' := E.right s l
    rw [Defect,step_other O] at h'
    exact h')
  have across (n : ℕ) (ha : Defect D g F W (R.axis s) (R.vertex s n) (upper R s n)) :
      F (R.vertex s n) * wide D g s = out (acrossInc R W s n) * F (upper R s n) := by
    rw [Defect,upper,step_wide] at ha
    exact ha
  have h₁ := compose (across 0 (E.start s)) right
  have h₂ := compose left (across m (E.finish s))
  rw [run_last O g s z h,← mul_assoc,(h.central _ _).eq.symm,mul_assoc,h₂,← mul_assoc] at h₁
  have e := mul_right_cancel h₁
  rw [stripInc,sub_eq_add_neg,out_add,out_neg,← e,mul_inv_cancel_right]

def involWeight (z : Dir → G) (h : Relations g z O.word) (i : Dir) : C G :=
  Additive.ofMul ⟨z i,Subgroup.mem_center_iff.mpr fun a => (h.central _ a).eq.symm⟩

theorem invol_twice (z : Dir → G) (h : Relations g z O.word) (i : Dir) :
    involWeight O g z h i + involWeight O g z h i = 0 :=
  out_inj (h.invol i)

theorem total_zero (z : Dir → G) (h : Relations g z O.word)
    (E : Edges R (Defect D g F W)) :
    (∑ i, (frontInc W i + backInc W i)) = 0 := by
  have he (s : Fin k) : rowSign R s • stripInc R W s = involWeight O g z h (R.axis s) := by
    have e : stripInc R W s = involWeight O g z h (R.axis s) :=
      out_inj (strip_defect O g z h E s)
    rw [e,rowSign]
    rcases eps_cases (height (R.T.u (s,R.first)) (R.T.v (s,R.first))) with h' | h'
    · rw [h',one_smul]
    rw [h',neg_smul,one_smul]
    exact neg_eq_of_add_eq_zero_left (invol_twice O g z h _)
  rw [boundary_total R W,← Finset.sum_fiberwise Finset.univ R.axis]
  apply Finset.sum_eq_zero
  intro i _
  have hi : ∀ s ∈ Finset.univ.filter (fun s => R.axis s = i),
      rowSign R s • stripInc R W s = involWeight O g z h i := by
    intro s hs
    rw [he,(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hi,Finset.sum_const]
  change R.pop i • involWeight O g z h i = 0
  obtain ⟨t,ht⟩ := O.counts i
  rw [ht,add_nsmul,← smul_add,invol_twice,smul_zero]

end Poly.HexStrip.Rows.Oct
