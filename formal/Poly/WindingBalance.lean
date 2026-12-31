module

public import Poly.WindingData
public import Poly.WindingRing
public import Poly.WindingEdge

@[expose] public section

/-! Pair one initial endpoint to one terminal endpoint on the same directed
line (either orientation is allowed). The pairing has a checked left inverse.
Its surjectivity follows by finiteness. No assumption about the order of
collinear subsegments or the absence of T-junctions is needed. -/

noncomputable section
namespace Poly.Winding
open Finset

def Face.total (u : Face) (n : ℕ) (z : ℂ) : ℤ :=
  edge z (val n u.a) (val n u.b) + edge z (val n u.b) (val n u.c) +
    edge z (val n u.c) (val n u.a)

theorem edge_rev (z x y : ℂ) : edge z x y = -edge z y x := by
  have h (p : ℂ) : weight z (y-x) p = weight z (x-y) p := by
    by_cases he : y = x
    · rw [he]
    · refine weight_parallel (sub_ne_zero.mpr he) (sub_ne_zero.mpr (Ne.symm he)) ?_ _ _
      simp only [det,Complex.sub_re,Complex.sub_im]
      ring
  rw [edge,edge,h,h]
  ring

theorem Face.total_rev (u : Face) (n : ℕ) (z : ℂ) : u.rev.total n z = -u.total n z := by
  simp only [total,rev]
  rw [edge_rev z (val n u.a) (val n u.c),edge_rev z (val n u.c) (val n u.b),
    edge_rev z (val n u.b) (val n u.a)]
  ring

private theorem three_ne {x y z : ℂ} (hp : 0 < det (y-x) (z-x)) :
    y ≠ x ∧ z ≠ y ∧ x ≠ z := by
  have hd : ∀ w : ℂ, det w w = 0 := fun w => by unfold det; ring
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp [det] at hp
  · rintro rfl
    rw [hd] at hp
    exact (lt_irrefl _ hp)
  · rintro rfl
    simp [det] at hp

theorem Face.side_ne {v : Face} {n : ℕ} (hp : 0 < det (val n v.b - val n v.a)
    (val n v.c - val n v.a)) (b : Bool) (i : ℕ) :
    let w := (if b then v else v.rev).side i
    val n w.2 - val n w.1 ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := three_ne hp
  cases b <;> simp only [side,rev,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> simp only [sub_ne_zero] <;> first
      | exact h₁
      | exact h₂
      | exact h₃
      | exact h₁.symm
      | exact h₂.symm
      | exact h₃.symm

namespace Diagram
variable {D : Diagram}

theorem Verified.side_ne (h : D.Verified) {i : ℕ} (hi : i < D.count*3) :
    val D.n (D.side i).2 - val D.n (D.side i).1 ≠ 0 := by
  have hp := h.positive.at_lt (show i/3 < D.count by omega)
  have hg := Face.side_ne (v := D.face (i/3)) (positive_spec h.arms hp)
    (decide (i/3 < D.k*D.t)) (i%3)
  simpa only [side,oriented,decide_eq_true_eq] using hg

def start (D : Diagram) (z : ℂ) (i : ℕ) : ℤ :=
  weight z (val D.n (D.side i).2 - val D.n (D.side i).1) (val D.n (D.side i).1)

def stop (D : Diagram) (z : ℂ) (i : ℕ) : ℤ :=
  weight z (val D.n (D.side i).2 - val D.n (D.side i).1) (val D.n (D.side i).2)

theorem Verified.zero (h : D.Verified) (z : ℂ) :
    (∑ i ∈ range (D.count*3), edge z (val D.n (D.side i).1) (val D.n (D.side i).2)) = 0 := by
  change (∑ i ∈ range (D.count*3), (D.start z i - D.stop z i)) = 0
  rw [sum_sub_distrib, sub_eq_zero]
  apply sum_permutation (p := D.mate) (q := D.back)
  intro i hi
  have hw := h.paired.at_lt hi
  simp only [matchOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hw
  obtain ⟨⟨⟨h₁,h₂⟩,he⟩,hp⟩ := hw
  refine ⟨h₁,h₂,?_⟩
  have e := weight_parallel (h.side_ne hi) (h.side_ne h₁) (parallel_spec h.arms hp) z
    (val D.n (D.side i).1)
  exact e.trans (congrArg (weight z _ ∘ val D.n) he)

private theorem one_face (D : Diagram) (z : ℂ) (i : ℕ) :
    (∑ j : Fin 3, edge z (val D.n (D.side (i*3+j.val)).1) (val D.n (D.side (i*3+j.val)).2)) =
      (D.oriented i).total D.n z := by
  have h (j : Fin 3) : D.side (i*3+j.val) = (D.oriented i).side j.val := by
    rw [side,show (i*3+j.val)/3 = i by omega,show (i*3+j.val)%3 = j.val by omega]
  simp only [h,Fin.sum_univ_three]
  rfl

theorem Verified.faces_zero (h : D.Verified) (z : ℂ) :
    (∑ i ∈ range D.count, (D.oriented i).total D.n z) = 0 := by
  have he := h.zero z
  rw [sum_grid] at he
  simp_rw [one_face] at he
  rwa [← Fin.sum_univ_eq_sum_range (fun i => (D.oriented i).total D.n z)]

theorem index_lt (t k : ℕ) (g : Fin k) (i : Fin t) : g.val*t+i.val < k*t :=
  calc
    _ < g.val*t+t := Nat.add_lt_add_left i.isLt _
    _ = (g.val+1)*t := (Nat.succ_mul g.val t).symm
    _ ≤ k*t := Nat.mul_le_mul_right t g.isLt

theorem face_at (D : Diagram) (g : Fin D.k) (i : Fin D.t) :
    D.face (g.val*D.t+i.val) = D.placed g.val i.val := by
  rw [face,ite_eq_left (index_lt _ _ g i),mul_comm g.val,
    Nat.mul_add_div (show 0 < D.t from Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt),Nat.div_eq_of_lt i.isLt,
    Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,add_zero]

theorem Verified.balanced (h : D.Verified) (z : ℂ) :
    (∑ g : Fin D.k, ∑ i : Fin D.t, (D.placed g.val i.val).total D.n z) =
      ∑ j : Fin D.n, (D.outer j.val).total D.n z := by
  have he := h.faces_zero z
  rw [count,sum_range_add,sum_grid,← Fin.sum_univ_eq_sum_range
    (fun j => (D.oriented (D.k*D.t+j)).total D.n z)] at he
  have hp (g : Fin D.k) (i : Fin D.t) :
      D.oriented (g.val*D.t+i.val) = D.placed g.val i.val := by
    rw [oriented,ite_eq_left (index_lt _ _ g i),face_at]
  have ho (j : ℕ) : D.oriented (D.k*D.t+j) = (D.outer j).rev := by
    have hge : ¬ D.k*D.t+j < D.k*D.t := by omega
    rw [oriented,ite_eq_right hge,face,ite_eq_right hge, Nat.add_sub_cancel_left]
  simp_rw [hp, ho, Face.total_rev] at he
  rwa [sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at he

end Diagram
end Poly.Winding
