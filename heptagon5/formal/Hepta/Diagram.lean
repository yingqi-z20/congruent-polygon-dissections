module
public import Hepta.CycleViews
public import Hepta.PeriodBlock

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Matrix

/-- Separate two angular origins. Only the relative angles within each
orientation are required to belong to μₘ. -/
structure Diagram (g : Fin 5 → Placement) (m : ℕ) where
  origin : Bool → Circle
  normalized : ∀ i, Gr.normCoeffs g origin i ^ m = 1

namespace Diagram
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)

theorem exists_of (L : Layout 7) (hg : L.realizes g) (hp : HasPeriod g m) :
    Nonempty (Diagram g m) := by
  obtain ⟨u,h⟩ := Gr.normalized hg hp
  exact ⟨⟨u,h⟩⟩

def coeff (i : Fin 5) : Cycle m := ⟨Gr.normCoeffs g D.origin i,D.normalized i⟩

theorem coeff_val (i) : (D.coeff i).val = (g i).u / D.origin (g i).rev := rfl

def axis : Circle := D.origin false * D.origin true

def row (v : Deck m) : View := (v.1,v.2.val * if v.1 then D.axis else 1)

def col (v : Deck m) : View := (v.1,v.2.val * D.origin v.1)

def perm (i : Fin 5) : Equiv.Perm (Deck m) := Equiv.prodShear
  (if (g i).rev then Equiv.swap false true else Equiv.refl _)
  (fun b => Equiv.mulRight (if b then (D.coeff i)⁻¹ else D.coeff i))

theorem match_perm (i) (v : Deck m) : D.col (D.perm i v) = (g i).perm (D.row v) := by
  obtain ⟨b,y⟩ := v
  cases b <;> cases h : (g i).rev <;>
    simp [row,col,perm,axis,Placement.perm,follow,Equiv.prodShear,h,coeff_val,mul_assoc] <;>
    simp only [div_eq_mul_inv] <;> ac_rfl

open Classical in
def matrix : Matrix (Deck m) (Deck m) Mass :=
  Matrix.of fun v w => ∑ i, if D.perm i v = w then X ((g i).vec (D.row v)) else 0

variable [NeZero m]

theorem apply_matrix (f : Deck m → Mass) (v : Deck m) :
    (D.matrix *ᵥ f) v = ∑ i, X ((g i).vec (D.row v)) * f (D.perm i v) := by
  classical
  simp only [mulVec,dotProduct,matrix,Matrix.of_apply,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem columns (w : Deck m) : modFive (∑ v, D.matrix v w) = 0 := by
  classical
  simp only [matrix,Matrix.of_apply,map_sum,apply_ite modFive,mod_X,map_zero]
  rw [sum_comm]
  have hu (i) : ∑ v, (if D.perm i v = w then (1 : ZMod 5) else 0) = 1 := by
    simpa using Equiv.sum_comp (D.perm i) (fun v => if v = w then (1 : ZMod 5) else 0)
  simp_rw [hu]
  simp
  decide

def posMark (u : Circle) (v : Deck m) : Mass := Cycle.plus ((D.row v).2 / u)
def negMark (u : Circle) (v : Deck m) : Mass := Cycle.plus (-((D.row v).2 / u))

theorem marks (h7 : 7 ∣ m) (u : Cycle m) :
    modFive (∑ v, D.posMark u.val v) ≠ 0 := by
  classical
  have ht (y : Circle) : ∑ v : Cycle m, weight (Cycle.plus (v.val*y/u.val)) =
      (if (y/u.val)^m = 1 then 7 else 0) := by
    simp only [mul_div_assoc]
    exact Cycle.mark_sum h7 _
  rw [modFive,RingHom.comp_apply,map_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  change (Int.castRingHom (ZMod 5))
    ((∑ v : Cycle m, weight (Cycle.plus (v.val*D.axis/u.val))) +
      ∑ v : Cycle m, weight (Cycle.plus (v.val*1/u.val))) ≠ 0
  rw [ht,ht,div_pow,div_pow,one_pow,Cycle.powers,div_one,div_one,ite_eq_left rfl]
  split_ifs
  all_goals decide

omit [NeZero m] in
theorem no_negative (h7 : 7 ∣ m) (ho : Odd m) (hn : D.axis ^ m ≠ -1) (u : Cycle m) :
    D.negMark u.val = 0 := by
  funext v
  apply Cycle.plus_zero
  intro he
  have h := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr he).trans h7)
  rw [ho.neg_pow,div_pow,Cycle.powers,div_one,row,mul_pow,Cycle.powers,one_mul] at h
  split at h
  · exact hn (neg_eq_iff_eq_neg.mp h)
  · rw [one_pow] at h
    have h' := congrArg (fun x : Circle => (x:ℂ)) h
    norm_num at h'

end Diagram
end Hepta
