module
public import Hepta.PetalBox
public import Hepta.RayBounds

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

def Param.p (t : Param) (ρ : ℂ) := (t.x:ℂ)+(t.y:ℂ)*(ρ^7-ρ^35)
def Param.leg (t : Param) (ρ : ℂ) (full : Bool) :=
  if full then (t.c:ℂ)+t.p ρ else (t.c:ℂ)

def Plane.add (v w : Plane) : Plane :=
  ⟨v.a+w.a,v.c+w.c,v.x+w.x,v.y+w.y,v.e+w.e⟩

def Plane.flip (v : Plane) : Plane :=
  ⟨-v.a,-v.c,-v.x,-v.y,v.e⟩

def Plane.anchor (j a n : ℕ) : Plane :=
  ⟨(16-(a:ℤ))*C ((n+6*j)%42)+a*C ((n+(6*j+6))%42),0,0,0,16⟩

def Plane.delta (full : Bool) (n : ℕ) : Plane :=
  if full then ⟨0,16*C (n%42),16*C (n%42),16*(C ((n+7)%42)-C ((n+35)%42)),288⟩
  else ⟨0,16*C (n%42),0,0,96⟩

def Plane.tracks (v : Plane) (t : Param) (s : ℝ) := |s - v.val t| ≤ v.e

namespace Plane
variable {ρ : ℂ} {t : Param} {v w : Plane} {a b : ℝ}

theorem tracks.add (hv : v.tracks t a) (hw : w.tracks t b) : (v.add w).tracks t (a+b) := by
  unfold tracks at *
  convert addAbs hv hw using 1
  · congr 1
    simp only [Plane.add,val,Int.cast_add]
    ring
  · simp [Plane.add]

theorem tracks.flip (hv : v.tracks t a) : v.flip.tracks t (-a) := by
  have he : v.flip.val t = -v.val t := by simp [Plane.flip,val]; ring
  rw [tracks,he,neg_sub_neg,abs_sub_comm]; exact hv

theorem eq {v : Plane} (h : v.tracks t a) (he : a=b) : v.tracks t b := he ▸ h

def seed (ρ : ℂ) (j a : ℕ) :=
  ((1/16:ℝ):ℂ)*(Track.start j a).pos ρ

theorem seed_mem (h : Compass ρ) (j a : ℕ) (ha : a ≤ 16) : seed ρ j a ∈ frame 7 1 := by
  have ht := Track.begin_mem h j a ha ⟨⟨.id,.id,.id,.id⟩,0,⟨0,[],[],[]⟩⟩ 0
  simpa only [seed,Track.val,ofReal_zero,zero_mul,add_zero] using ht

theorem anchor_ok (h : Compass ρ) (t : Param) (j a n : ℕ) (ha : a ≤ 16) :
    (anchor j a n).tracks t ((ρ^n * seed ρ j a).re * H * 16) := by
  have hv := Track.errA h ⟨⟨.id,.id,.id,.id⟩,0,⟨0,[],[],[]⟩⟩ (.start j a) n (by exact decide_eq_true ha)
  rw [seed,mul_left_comm,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  unfold tracks
  convert hv using 1
  · congr 1
    simp only [anchor,val,Track.read,Int.cast_zero,zero_mul,add_zero]
    ring
  · simp [anchor]

theorem delta_ok (h : Compass ρ) (ht : t.bounded) (full : Bool) (n : ℕ) :
    (delta full n).tracks t ((ρ^n*t.leg ρ full).re * H * 16) := by
  have ha := mulAbs ht.1 (h.estimate n)
  have hb := mulAbs ht.2.1 (h.estimate n)
  have hc := mulAbs ht.2.2 (subAbs (h.estimate (n+7)) (h.estimate (n+35)))
  cases full
  · simp only [tracks,delta,Param.leg,val,Bool.false_eq_true,ite_false,Int.cast_zero,zero_add,
      zero_mul,add_zero,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    push_cast
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2]
  · have he := addAbs (addAbs ha hb) hc
    simp only [tracks,delta,Param.leg,Param.p,val,ite_true,Int.cast_zero,zero_add,
      mul_add,mul_left_comm (ρ^n) (t.y:ℂ),mul_sub,← pow_add,add_re,sub_re,mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero]
    push_cast
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

end Plane
end Hepta.Petal
