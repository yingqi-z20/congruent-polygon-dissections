module

public import Poly.HexStripCumulative

@[expose] public section

/-! A discrete boundary formula for arbitrary integer corner weights
on the four lifted coordinates. Only the four vertices of each face
enter, irrespective of all junctions in its sides. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

def plus (M t : ℕ) : Vec := fun j => if j.val < t then M else 0
def minus (M t : ℕ) : Vec := fun j => if j.val < t then 0 else M

def outer (M : ℕ) (W : Dir → Vec → ℤ) : ℤ := ∑ i : Dir,
  (W i (plus M (i.val+1)) - W i (plus M i.val) +
   (W i (minus M (i.val+1)) - W i (minus M i.val)))

def rectangle (W : Vec → ℤ) (x y u v : Vec) := W y - W x - (W v - W u)

namespace PerpData
variable (D : R.PerpData)

def diff (s : Fin k) (l : Fin m) (W : Vec → ℤ) : ℤ :=
  rectangle W (D.pos s l.val) (D.top s l.val) (D.pos s (l.val+1)) (D.top s (l.val+1))

def charge (W : Dir → Vec → ℤ) (s : Fin k) (l : Fin m) : ℤ :=
  R.sense s * R.orient s * (D.diff s l (W (R.axis s)) - D.diff s l (W (R.A.V (s,l))))

theorem sum_diff (s : Fin k) (W : Vec → ℤ) :
    ∑ l, D.diff s l W =
      (W (D.top s 0) - W (D.pos s 0)) - (W (D.top s m) - W (D.pos s m)) := by
  let F (l : ℕ) := W (D.pos s l) - W (D.top s l)
  have h := Finset.sum_range_sub F m
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro l _
    unfold F diff rectangle
    abel
  · unfold F
    abel

def realWeight (W : Vec → ℤ) (z : ℂ) : ℝ := W (D.point z)

theorem real_plus (W : Vec → ℤ) {t : ℕ} (ht : t ≤ 4) :
    D.realWeight W (root (2*4)^t) = (W (plus D.M t) : ℝ) := by
  have e : D.point (root (2*4)^t) = plus D.M t := by
    funext j
    simp only [point,X,Paving.lift,Paving.Coord.vertex _ R.hn t ht,plus]
    split <;> simp
  rw [realWeight,e]

theorem real_minus (W : Vec → ℤ) {t : ℕ} (ht : t ≤ 4) :
    D.realWeight W (-(root (2*4)^t)) = (W (minus D.M t) : ℝ) := by
  have e : D.point (-(root (2*4)^t)) = minus D.M t := by
    funext j
    simp only [point,X,Paving.lift,Paving.Coord.opposite _ R.hn t ht,minus]
    split <;> simp
  rw [realWeight,e]

private theorem local_flux (W : Vec → ℤ) (s : Fin k) (l : Fin m) (i : Dir) :
    flux (R.T.tile (s,l)) (edge i) (D.realWeight W) =
    ((R.sense s:ℝ) * R.orient s) *
      ((if i = R.axis s then (D.diff s l W:ℝ) else 0) -
       (if i = R.A.V (s,l) then (D.diff s l W:ℝ) else 0)) := by
  have he : (D.diff s l W:ℝ) =
      D.realWeight W (R.T.p (s,l)+R.T.u (s,l)) - D.realWeight W (R.T.p (s,l)) -
      (D.realWeight W (R.T.p (s,l)+R.T.u (s,l)+R.T.v (s,l)) -
        D.realWeight W (R.T.p (s,l)+R.T.v (s,l))) := by
    simp only [diff,rectangle,pos,top,R.vertex_at,R.vertex_next,sweep,realWeight,
      ← R.same s l R.first,Int.cast_sub,add_right_comm (R.T.p (s,l)) (R.T.v (s,l))]
  have hs := congrArg (Int.cast (R := ℝ)) (R.face_sign s l)
  rw [Int.cast_mul,eps_cast,polarity] at hs
  rw [Paving.tile,flux_para (R.T.hu _) (R.T.hv _) (edge_ne R.hn i),hs,← he]
  simp only [R.A.height_u R.hn,R.A.height_v R.hn,R.hu]
  by_cases hi : i = R.axis s
  · simp [hi,R.leg_ne]
  · simp only [hi,false_or,↓reduceIte]
    split <;> simp

theorem total_charge (W : Dir → Vec → ℤ) :
    ∑ s, ∑ l, D.charge W s l = outer D.M W := by
  apply Int.cast_injective (α := ℝ)
  unfold charge outer
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_add]
  have h (i : Dir) := R.T.sum_flux (edge_ne R.hn i) (D.realWeight (W i))
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  have hg (i : Dir) : i.val+1 ≤ 4 := i.isLt
  simp only [R.T.flux_sides R.hn,D.real_plus _ (hg _),D.real_minus _ (hg _)] at he
  have hf (i : Dir) : i.val ≤ 4 := i.isLt.le
  simp only [D.real_plus _ (hf _),D.real_minus _ (hf _)] at he
  refine Eq.trans ?_ he
  rw [Finset.sum_comm (f := fun i t =>
    flux (R.T.tile t) (edge i) (D.realWeight (W i))),Fintype.sum_prod_type]
  simp [local_flux,← Finset.mul_sum,Finset.sum_sub_distrib]

end PerpData
end Poly.HexStrip.Rows
