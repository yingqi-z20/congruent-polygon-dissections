module
public import Hepta.OffCost

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}

structure Enclosure where
  start : Form
  stop : Form
  cost : Weight

def Enclosure.check (u : Segment) (w : Crate) (v : Enclosure) :=
  sufficient u v.cost w v.start && sufficient u v.cost w v.stop

def Enclosure.flip (v : Enclosure) : Enclosure := ⟨v.start.flip,v.stop.flip,v.cost⟩

def Enclosure.tracks (u : Segment) (t : Param4) (f : ℝ → ℝ) (v : Enclosure) :=
  v.start.tracks t (f (eval u.l)) ∧ v.stop.tracks t (f (eval u.r)) ∧
  ∀ p, 0 ≤ p → p ≤ 1 → |dev (eval u.l) (eval u.r) p f| ≤ fee u v.cost t

namespace Enclosure
variable {u : Segment} {t : Param4} {f : ℝ → ℝ} {v : Enclosure}

theorem minus (h : v.tracks u t f) : v.flip.tracks u t (fun w => -f w) := by
  refine ⟨h.1.flip,h.2.1.flip,fun p hp hp' => ?_⟩
  have he : dev (eval u.l) (eval u.r) p (fun w => -f w) = -dev (eval u.l) (eval u.r) p f := by
    unfold dev
    ring
  rw [he,abs_neg]
  exact h.2.2 p hp hp'

theorem positive {w : Crate} {x : ℝ} (h : v.tracks u t f) (hw : w.has t)
    (hx : u.contains x) (hc : v.check u w) : 0 < f x := by
  rw [check,Bool.and_eq_true] at hc
  obtain ⟨p,hp,hp',rfl⟩ := Segment.param hx
  have hi := (abs_le.mp (h.2.2 p hp hp')).1
  have hl := sufficient_ok h.1 hw hc.1
  have hr := sufficient_ok h.2.1 hw hc.2
  have hm : fee u v.cost t < (1-p)*f (eval u.l) + p*f (eval u.r) := by
    rcases le_total (f (eval u.l)) (f (eval u.r)) with h₁|h₁
    · nlinarith only [hl,mul_le_mul_of_nonneg_left h₁ hp]
    · nlinarith only [hr,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp')]
  unfold dev at hi
  linarith only [hm,hi]

end Enclosure

namespace Cord

def upper (x : ℤ) (r : Cord) (k : ℕ) :=
  (r.read x (6*k+3) 0).add Offset.level.flip

def band (u : Segment) (r : Cord) (k : ℕ) : Enclosure :=
  ⟨r.upper u.l k,r.upper u.r k,r.weight 0⟩

def test (ρ : ℂ) (t : Param4) (r : Cord) (k : ℕ) (w : ℝ) :=
  (r.proj ρ t (6*k+3) 0 w - (ρ^3).re)*H*4096

theorem test_ok {t : Param4} (h : Compass ρ) (ht : t.legal) (u : Segment)
    (r : Cord) (hv : r.valid) (k : ℕ) :
    (r.band u k).tracks u t (r.test ρ t k) := by
  have he (x) : (r.upper x k).tracks t (r.test ρ t k (eval x)) :=
    Form.eq ((r.read_ok h ht x hv (6*k+3) 0).add (Offset.level_ok h t).flip)
      (by unfold test; ring)
  refine ⟨he _,he _,fun p hp hp' => ?_⟩
  have ha := deviation h t r hv (6*k+3) 0 (eval u.l) (eval u.r) p hp hp'
  have hh : dev (eval u.l) (eval u.r) p (r.test ρ t k) =
      dev (eval u.l) (eval u.r) p (r.proj ρ t (6*k+3) 0)*H*4096 := by
    unfold dev test
    ring
  rw [hh,abs_mul,abs_mul,abs_of_pos Hpos,abs_of_pos (by norm_num : (0:ℝ)<4096)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha Hpos.le) (by norm_num)

theorem test_eq {t : Param4} (r : Cord) (k : ℕ) (x : ℝ) :
    r.test ρ t k x = ((ρ^(6*k+3)*r.val ρ t x).re-(ρ^3).re)*((H:ℝ)*4096) := by
  simp only [test,proj,Arc.dir,zpow_zero,mul_one,mul_assoc]

end Cord
end Hepta.Offset


