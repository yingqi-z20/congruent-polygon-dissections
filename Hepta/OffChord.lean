module
public import Hepta.OffVertical

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Dual

/-- After charging the interpolation error and the two rounding errors we
only need two integer affine lower bounds for the arc. -/
structure Row where
  a : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  e : ℤ
  deriving Repr

namespace Row
def val (v : Row) (t : Param4) : ℝ := v.a+v.c*t.c+v.x*t.x+v.y*t.y+v.e*t.e

def floor (v : Row) : ℤ :=
  100*v.a - 25*|2*v.c-2*v.e-v.x| - 29*|2*v.c+2*v.e+v.x| - 100*|v.x| - 58*|v.y|

theorem floor_ok {t : Param4} (h : Tight t) (v : Row) : (v.floor:ℝ) ≤ 100*v.val t := by
  have est (a r b : ℝ) (hb : |r| ≤ b) : -(b*|a|) ≤ a*r := by
    rw [mul_comm b]
    exact (abs_le.mp (mulAbs (le_refl |a|) hb)).1
  simp only [floor,val,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_abs]
  linarith only [est (2*v.c-2*v.e-v.x) _ _ h.sub,est (2*v.c+2*v.e+v.x) _ _ h.add,
    est v.x _ _ h.shift,est v.y _ _ h.vert]

def zero : Row := ⟨0,0,0,0,0⟩
def add (a b : Row) : Row := ⟨a.a+b.a,a.c+b.c,a.x+b.x,a.y+b.y,a.e+b.e⟩
def times (v : Row) (k : ℕ) : Row := ⟨k*v.a,k*v.c,k*v.x,k*v.y,k*v.e⟩

theorem add_val (v w : Row) (t : Param4) : (v.add w).val t=v.val t+w.val t := by
  simp [add,val]
  ring

theorem times_val (v : Row) (k : ℕ) (t : Param4) : (v.times k).val t=k*v.val t := by
  simp [times,val]
  ring

end Row

def cost (v : Weight) : ℤ := 50*v.a+50*|v.c|+133*|v.p|+50*|v.e|

theorem cost_ok {t : Param4} (h : Tight t) (v : Weight) :
    50*v.paid t ≤ (cost v:ℝ) := by
  have hh : |t.x|+2*|t.y| ≤ 133/50 := by linarith only [h.x,h.vert]
  have est (a r b : ℝ) (hr : 0≤r) (hb : r≤b) : a*r ≤ |a| * b :=
    mul_le_mul (le_abs_self _) hb hr (abs_nonneg _)
  simp only [cost,Weight.paid,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_abs]
  linarith only [est v.c _ _ (abs_nonneg _) h.c,est v.p _ _ (by positivity) hh,
    est v.e _ _ (abs_nonneg _) h.e]

def bill (u : Segment) (v : Weight) : ℤ :=
  -((-u.extra*256*cost v)/(50*Segment.factor))

theorem bill_ok {t : Param4} (h : Tight t) (u : Segment) (v : Weight) :
    fee u v t ≤ (bill u v:ℝ) := by
  have he : (-u.extra*256*cost v)/(50*Segment.factor)*(50*Segment.factor)
      ≤ -u.extra*256*cost v :=
    Int.ediv_mul_le _ (by decide)
  have hf : u.extra*256*cost v ≤ bill u v*(50*Segment.factor) := by
    unfold bill
    simp only [neg_mul] at he ⊢
    exact neg_le_neg_iff.mp (by rwa [neg_neg])
  have hg : (u.extra:ℝ)*256*cost v ≤ (bill u v:ℝ)*(50*(Segment.factor:ℝ)) := by
    exact_mod_cast hf
  have hn : 0 ≤ (u.extra:ℝ)*256 := by
    unfold Segment.extra
    push_cast
    have := Hpos
    positivity
  have hk := (mul_le_mul_of_nonneg_left (cost_ok h v) hn).trans hg
  rw [Segment.extra_eq] at hk
  apply le_of_mul_le_mul_right _ (show 0 < 50*(Segment.factor:ℝ) from
    mul_pos (by norm_num) Segment.factor_pos)
  unfold fee
  convert hk using 1
  ring

def reduce (f : Form) (e : ℤ) : Row := ⟨f.a-f.err-e,f.c,f.x,f.y,f.e⟩

theorem reduces {t : Param4} (h : Tight t) {u : Segment} {v : Weight} {f : Form}
    {s : ℝ} (hf : f.tracks t s) : (reduce f (bill u v)).val t ≤ s-fee u v t := by
  have ha := (abs_le.mp hf).1
  simp only [reduce,Row.val,Form.val,Int.cast_sub] at ha ⊢
  linarith only [ha,bill_ok h u v]

structure Chord where
  a : Row
  b : Row
  deriving Repr

def chord (u : Segment) (z : Enclosure) : Chord :=
  let e := bill u z.cost
  ⟨reduce z.start e,reduce z.stop e⟩

def Chord.val (v : Chord) (t : Param4) (p : ℝ) := (1-p)*v.a.val t+p*v.b.val t

theorem chord_ok {t : Param4} (h : Tight t) {u : Segment} {z : Enclosure}
    {f : ℝ → ℝ} (hf : z.tracks u t f) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (chord u z).val t p ≤ f ((1-p)*eval u.l+p*eval u.r) := by
  have ha := mul_le_mul_of_nonneg_left (reduces (u:=u) (v:=z.cost) h hf.1) (sub_nonneg.mpr hp')
  have hb := mul_le_mul_of_nonneg_left (reduces (u:=u) (v:=z.cost) h hf.2.1) hp
  have hc := (abs_le.mp (hf.2.2 p hp hp')).1
  unfold dev at hc
  simp only [chord,Chord.val]
  linarith only [ha,hb,hc]

end Dual
end Hepta.Offset

