module
public import Hepta.BowShot
public import Hepta.BowPlan

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open Petal
open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem piece {w : ℂ} (hw : w∈M.L.P) : ‖w‖≤2 := by
  have h := norm_sub_le ((M.c:ℂ)+w) (M.c:ℂ)
  rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,M.inside_hub,frame_disk (M.central hw)]

theorem displacement {w A : ℂ} (hw : w∈M.L.P) (ha : M.L.f 0 w=A) : ‖A-M.t‖≤2 := by
  rw [← ha,M.single,add_sub_cancel_left,norm_mul,Circle.norm_coe,one_mul]
  exact piece hw

theorem size_t (M : Hub) : ‖M.t‖≤3 := by
  obtain ⟨w,hw⟩ := M.L.thick.mono interior_subset
  have he := norm_sub_le (M.L.f 0 w) (M.L.f 0 w-M.t)
  rw [sub_sub_cancel] at he
  linarith only [he,frame_disk (M.along 0 hw),displacement hw (rfl:M.L.f 0 w=M.L.f 0 w)]

def pt : Point := ⟨M.t,-M.c,neg_nonneg.mpr B.negative.le,
  (neg_le_abs _).trans M.inside_hub.le,size_t M⟩

def job : Job := ⟨B.m, if B.δ=B.m/7 then 2*(B.m:ℤ) else -2*B.m,B.special⟩
def angles : Angles := ⟨B.d,B.r,B.q⟩
def choice (e : Bool) := if e then B.hi else B.lo
def idx := 4*B.hi+B.lo

theorem center : (B.job.center:ℝ)/14=B.δ := by
  simp only [job]
  split
  · push_cast
    linarith
  push_cast
  linarith [B.pose.chord.orient.resolve_left (by assumption)]

theorem edge (e : Bool) :
    ray (B.job.edge e/14) = if e then chordR B.m B.δ else chordL B.m B.δ := by
  have he := B.center
  have hm : B.job.m=B.m := rfl
  cases e <;> simp only [Job.edge,Bool.false_eq_true,ite_true,ite_false,hm,chordL,chordR] <;>
    congr 1 <;> push_cast <;> linarith

theorem ending (e : Bool) : M.Endpoint (ray (B.job.edge e/14)) (B.choice e) := by
  rw [B.edge]
  cases e
  · exact B.left
  exact B.right

theorem rooted (e : Bool) : ray (B.job.edge e/14)^7=1 := by
  rw [B.edge]
  cases e
  · have hh := B.pose.chord.seven 0
    rw [show B.δ+(2*↑(0:ℕ)-B.m)/7=B.δ-(B.m:ℝ)/7 by push_cast;ring] at hh
    exact hh
  have hh := B.pose.chord.seven B.m
  rw [show B.δ+(2*B.m-(B.m:ℝ))/7=B.δ+(B.m:ℝ)/7 by ring] at hh
  exact hh

theorem rot : ray (B.job.rot.eval B.angles)=(M.u:ℂ) := by
  rw [B.pose.u,Job.rot,Form.eval]
  dsimp only [angles]
  rw [B.center]
  push_cast
  congr 1
  ring

theorem lrot : ray (lhs.eval B.angles)=(M.a:ℂ) := by
  rw [B.pose.a,lhs,Form.eval]
  dsimp only [angles]
  push_cast
  congr 1
  ring

theorem rrot : ray (rhs.eval B.angles)=(M.b:ℂ) := by
  rw [B.pose.b,rhs,Form.eval]
  dsimp only [angles]
  push_cast
  congr 1
  ring

theorem mark (i : ℕ) : ray ((arc i).eval B.angles)=(M.trackMark i:ℂ) := by
  simp only [arc,trackMark]
  split_ifs <;> simp only [Form.eval_add,ray_add,B.lrot,B.rrot,
    bend,Circle.coe_mul,pow_two]

end Hepta.Mirror.Hub.Bar

