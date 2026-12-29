module
public import Hepta.MixDense
public import Hepta.MixNegative

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Normal
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}

open Play
variable (a : M.Normal x y)
include a


theorem short (hd : 5/7<y-x) : ¬ M.E 164 0 := by
  intro h
  apply a.blocked shortWide_closed (by simp [shortWide]) _ h h
  intro r hr
  simp only [shortWide,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> simp [Row.ok,Row.eval] <;> try constructor
  all_goals linarith [a.diff]

theorem bend_avoid (hn : x+y≠1/2) :
    ∀ p∈([⟨2,2⟩,⟨-2,-2⟩] : List Site), M.bearing p≠1 := by
  have hu : (M.a*M.b)^2≠1 := by
    intro h
    rw [← a.ha,← a.hb,← tick_add,← tick_nat] at h
    obtain ⟨k,hk⟩ := tick_iff.mp h
    norm_num at hk
    have ht : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith [a.xp,a.xy])
    have he : k<2 := by exact_mod_cast (show (k:ℝ)<2 by linarith [a.bounded])
    have hk' : k=1 := by omega
    rw [hk',Int.cast_one] at hk
    exact hn (by linarith)
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> dsimp only [bearing]
  · rw [← mul_zpow,zpow_ofNat];exact hu
  rw [← mul_zpow,zpow_neg,zpow_ofNat,ne_eq,inv_eq_one]
  exact hu

def Long (M : Hub) (x y : ℝ) := M.c<0 ∧ y-x<5/7

theorem base (d : Long M x y) : Satisfies ⟨x,y,0⟩ negHalf.rows := by
  intro r hr
  simp only [negHalf,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> simp [Row.ok,Row.eval] <;> constructor <;> linarith [a.y_big d.1,d.2]

theorem exceptional (d : Long M x y) (h : M.E 64 20) :
    x+y=1/2 ∧ 5/56≤x ∧ x≤3/28 ∧ ¬M.E 72 0 := by
  refine ⟨?_,?_,?_,fun g => a.blocked negWide_closed (by simp [negWide]) (a.base d) h g⟩
  · by_contra hh
    exact a.blocked negBend_closed (a.bend_avoid hh) (a.base d) h h
  · by_contra! hh
    apply a.blocked negLow_closed (by simp [negLow]) _ h h
    intro r hr
    simp only [negLow,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [Row.ok,Row.eval] <;> constructor <;> linarith [a.y_big d.1,d.2]
  by_contra! hh
  apply a.blocked negHigh_closed (by simp [negHigh]) _ h h
  intro r hr
  simp only [negHigh,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp [Row.ok,Row.eval] <;> constructor <;> linarith [a.y_big d.1,d.2]

theorem half (d : Long M x y) : ¬ M.E 112 0 :=
  fun h => a.blocked negHalf_closed (by simp [negHalf]) (a.base d) h h

theorem long_cases (d : Long M x y) :
    (x+y=1/2 ∧ 5/56≤x ∧ x≤3/28 ∧ ¬M.E 72 0) ∨
    (¬M.E 64 20 ∧ ¬M.E 84 0) ∨ (¬M.E 64 14 ∧ ¬M.E 98 0) ∨ (¬M.E 64 7 ∧ ¬M.E 112 0) := by
  by_cases hh : M.E 64 20
  · exact .inl (a.exceptional d hh)
  by_cases he : M.E 84 0
  · by_cases hm : M.E 98 0
    · exact .inr (.inr (.inr ⟨fun h => a.blocked negNarrow_closed (by simp [negNarrow]) (a.base d) hm h, a.half d⟩))
    exact .inr (.inr (.inl ⟨fun h => a.blocked negMedium_closed (by simp [negMedium]) (a.base d) he h,hm⟩))
  exact .inr (.inl ⟨hh,he⟩)

end Hepta.Mirror.Hub.Normal

