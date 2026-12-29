module
public import Hepta.OffWorld

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


def edgeA (j : ℕ) := j%100
def reach (j : ℕ) := if j<100 then 64 else j/100
def good (j : ℕ) := edgeA j≤64 ∧ reach j≤64
instance (j : ℕ) : Decidable (good j) := by unfold good;infer_instance

def A0 (j : ℕ) : ℤ := ((reach j):ℤ)*(64-edgeA j)
def A1 (j : ℕ) : ℤ := ((reach j):ℤ)*edgeA j

theorem factors {j : ℕ} (h : good j) :
    0≤A0 j ∧ 0≤A1 j ∧ A0 j+A1 j≤4096 := by
  have hh : (edgeA j : ℤ)≤64 := by exact_mod_cast h.1
  have ht : (reach j : ℤ)≤64 := by exact_mod_cast h.2
  exact ⟨mul_nonneg (by simp) (sub_nonneg.mpr hh),by unfold A1;positivity,
    by unfold A0 A1;linarith⟩

def seed (ρ : ℂ) (i j : ℕ) := ((A0 j:ℂ)*ρ^(6*i)+(A1 j:ℂ)*ρ^(6*i+6))/4096

theorem seed_ok (h : Compass ρ) (i j : ℕ) (h₀ : good j) : seed ρ i j ∈ frame 7 1 := by
  obtain ⟨ha,hb,hc⟩ := factors h₀
  let x := (A0 j:ℝ)/4096
  let y := (A1 j:ℝ)/4096
  have hx : 0 ≤ x := by unfold x;positivity
  have hy : 0 ≤ y := by unfold y;positivity
  have hh : x+y≤1 := by
    have ht : (A0 j:ℝ)+A1 j ≤4096 := by exact_mod_cast hc
    unfold x y
    linarith
  have ht := (spin_frame (h.corner i)).mpr (frame_triangle h.seventh.pow_eq_one hx hy hh)
  rw [real_smul,real_smul] at ht
  rw [show seed ρ i j = ρ^(6*i)*((x:ℂ)*1+(y:ℂ)*ρ^6) by
    unfold seed x y
    push_cast
    rw [pow_add]
    ring]
  exact ht

structure Param4 extends Param where
  e : ℝ

def Param4.legal (t : Param4) := t.toParam.bounded ∧ |t.e|≤16

structure Form where
  a : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  e : ℤ
  err : ℤ
  deriving Repr

namespace Form
def val (v : Form) (t : Param4) : ℝ :=
  v.a+v.c*t.c+v.x*t.x+v.y*t.y+v.e*t.e

def tracks (v : Form) (t : Param4) (s : ℝ) := |s-v.val t| ≤ v.err

def flip (v : Form) : Form := ⟨-v.a,-v.c,-v.x,-v.y,-v.e,v.err⟩
def add (v w : Form) : Form :=
  ⟨v.a+w.a,v.c+w.c,v.x+w.x,v.y+w.y,v.e+w.e,v.err+w.err⟩

variable {v w : Form} {t : Param4} {a b : ℝ}
theorem tracks.add (hv : v.tracks t a) (hw : w.tracks t b) : (v.add w).tracks t (a+b) := by
  unfold tracks at *
  convert addAbs hv hw using 1
  · congr 1
    simp only [Form.add,val,Int.cast_add]
    ring
  · simp [Form.add]

theorem tracks.flip (hv : v.tracks t a) : v.flip.tracks t (-a) := by
  have he : v.flip.val t = -v.val t := by simp [Form.flip,val];ring
  rw [tracks,he,neg_sub_neg,abs_sub_comm];exact hv

theorem eq (h : v.tracks t a) (he : a=b) : v.tracks t b := he ▸ h
end Form

end Hepta.Offset
