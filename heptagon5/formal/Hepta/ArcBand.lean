module
public import Hepta.ArcCost

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


structure Band where
  start : Petal.Plane
  stop : Petal.Plane
  cost : Load

def Band.check (u : Segment) (w : Box) (v : Band) :=
  enough u v.cost w v.start && enough u v.cost w v.stop

def Band.flip (v : Band) : Band := ⟨v.start.flip,v.stop.flip,v.cost⟩

def Band.tracks (u : Segment) (t : Param) (f : ℝ → ℝ) (v : Band) :=
  v.start.tracks t (f (eval u.l)) ∧ v.stop.tracks t (f (eval u.r)) ∧
  ∀ p, 0 ≤ p → p ≤ 1 → |dev (eval u.l) (eval u.r) p f| ≤ margin u v.cost t

namespace Band
variable {u : Segment} {t : Param} {f : ℝ → ℝ} {v : Band}

theorem minus (h : v.tracks u t f) : v.flip.tracks u t (fun w => -f w) := by
  refine ⟨h.1.flip,h.2.1.flip,fun p hp hp' => ?_⟩
  have he : dev (eval u.l) (eval u.r) p (fun w => -f w) = -dev (eval u.l) (eval u.r) p f := by
    unfold dev
    ring
  rw [he,abs_neg]
  exact h.2.2 p hp hp'

theorem positive {w : Box} {x : ℝ} (h : v.tracks u t f) (hw : w.has t)
    (hx : u.contains x) (hc : v.check u w) : 0 < f x := by
  rw [check,Bool.and_eq_true] at hc
  obtain ⟨p,hp,hp',rfl⟩ := Segment.param hx
  have hi := (abs_le.mp (h.2.2 p hp hp')).1
  have hl := enough_ok h.1 hw hc.1
  have hr := enough_ok h.2.1 hw hc.2
  have hm : margin u v.cost t < (1-p)*f (eval u.l) + p*f (eval u.r) := by
    rcases le_total (f (eval u.l)) (f (eval u.r)) with h₁|h₁
    · nlinarith only [hl,mul_le_mul_of_nonneg_left h₁ hp]
    · nlinarith only [hr,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp')]
  unfold dev at hi
  linarith only [hm,hi]

end Band

namespace Rope

def upper (x : ℤ) (r : Rope) (k : ℕ) :=
  (r.read x (6*k+3) 0).add Plane.level.flip

def band (u : Segment) (r : Rope) (k : ℕ) : Band :=
  ⟨r.upper u.l k,r.upper u.r k,r.weight 0⟩

def test (ρ : ℂ) (t : Param) (r : Rope) (k : ℕ) (w : ℝ) :=
  (r.proj ρ t (6*k+3) 0 w - (ρ^3).re)*H*16

theorem test_ok {t : Param} (h : Compass ρ) (ht : t.bounded) (u : Segment)
    (r : Rope) (hv : r.valid) (k : ℕ) :
    (r.band u k).tracks u t (r.test ρ t k) := by
  have he (x) : (r.upper x k).tracks t (r.test ρ t k (eval x)) :=
    Plane.eq ((r.read_ok h ht x hv (6*k+3) 0).add (Plane.level_ok h t).flip)
      (by unfold test; ring)
  refine ⟨he _,he _,fun p hp hp' => ?_⟩
  have ha := deviation h t r hv (6*k+3) 0 (eval u.l) (eval u.r) p hp hp'
  have hh : dev (eval u.l) (eval u.r) p (r.test ρ t k) =
      dev (eval u.l) (eval u.r) p (r.proj ρ t (6*k+3) 0)*H*16 := by
    unfold dev test
    ring
  rw [hh,abs_mul,abs_mul,abs_of_pos Hpos,abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha Hpos.le) (by norm_num)

theorem test_eq {t : Param} (r : Rope) (k : ℕ) (x : ℝ) :
    r.test ρ t k x = ((ρ^(6*k+3)*r.val ρ t x).re-(ρ^3).re)*((H:ℝ)*16) := by
  simp only [test,proj,dir,zpow_zero,mul_one,mul_assoc]

end Rope
end Hepta.Arc

