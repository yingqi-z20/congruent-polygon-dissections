module
public import Hepta.RankSpecialize
public import Hepta.Divisibility

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Matrix Module

variable {I J K : Type*} [Fintype J] [Field K]

def nullity (A : Matrix I J K) := finrank K (LinearMap.ker A.mulVecLin)

theorem rank_nullity (A : Matrix I J K) : A.rank + nullity A = Fintype.card J := by
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,Module.finrank_pi] at he
  exact he

theorem specialization_bound [Fintype I] (A : Matrix I J Mass) (f : Mass →+* K) :
    nullity (A.map intoFrac) ≤ nullity (A.map f) := by
  have h := Height.specialize_rank A intoFrac intoFrac_inj f
  have ha := rank_nullity (A.map intoFrac)
  have hb := rank_nullity (A.map f)
  omega

def collapse (K : Type*) [Field K] := (Int.castRingHom K).comp weight

@[simp] theorem collapse_X (x) : collapse K (X x) = 1 := by simp [collapse]

theorem groups_eq {m} (h : 7 ∣ m) : m.totient = 6 * groups m := by
  have h₆ : 6 ∣ m.totient := Nat.totient_dvd_of_dvd h
  exact (Nat.mul_div_cancel' h₆).symm

namespace Diagram
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m) {L : Layout 7}

def angular (K : Type*) [Field K] := D.matrix.map (collapse K)

theorem angular_apply (f : Deck m → K) (v : Deck m) :
    (D.angular K *ᵥ f) v = ∑ i, f (D.perm i v) := by
  classical
  simp only [angular,mulVec,dotProduct,Matrix.map_apply,matrix,Matrix.of_apply,
    map_sum,apply_ite (collapse K),collapse_X,map_zero,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The two lower bounds, and the angular lower bound over every field. -/
theorem kernel_bounds (hg : L.realizes g) (h7 : 7 ∣ m) :
    4 * groups m ≤ nullity (D.matrix.map intoFrac) ∧
    5 * groups m ≤ nullity (D.angular (ZMod 5)) ∧
    ∀ (K : Type*) [Field K], 4 * groups m ≤ nullity (D.angular K) := by
  have hc := D.counts hg h7 true (by simp)
  simp only [Counts,demand,ite_true] at hc
  have h := rank_nullity (D.matrix.map intoFrac)
  have h' := rank_nullity (D.matrix.map modFive)
  have hu : 4 * groups m ≤ nullity (D.matrix.map intoFrac) := by omega
  refine ⟨hu,?_,fun K _ => hu.trans (specialization_bound _ (collapse K))⟩
  change 5 * groups m ≤ nullity (D.matrix.map modFive)
  omega

theorem stronger_bounds (hg : L.realizes g) (h7 : 7 ∣ m)
    (ho : Odd m) (hn : D.axis ^ m ≠ -1) :
    5 * groups m ≤ nullity (D.matrix.map intoFrac) ∧
    6 * groups m ≤ nullity (D.angular (ZMod 5)) := by
  have hc := D.counts hg h7 false (fun _ => ⟨ho,hn⟩)
  simp only [Counts,demand,Bool.false_eq_true,ite_false] at hc
  have h := rank_nullity (D.matrix.map intoFrac)
  have h' := rank_nullity (D.matrix.map modFive)
  change _ ∧ 6 * groups m ≤ nullity (D.matrix.map modFive)
  omega

theorem four_modes (hg : L.realizes g) (h7 : 7 ∣ m) :
    2 * m.totient ≤ 3 * nullity (D.angular ℂ) := by
  have hh := (D.kernel_bounds hg h7).2.2 ℂ
  rw [groups_eq h7]
  omega

end Diagram
end Hepta
