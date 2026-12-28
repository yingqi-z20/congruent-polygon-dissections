module
public import Hepta.RayBounds

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


/-- Integer test on an end of a closed interval. rev=true means the inward sign. -/
def Sample.accept (v : Sample) (D k : ℤ) (rev : Bool) : Bool :=
  decide (32*D + v.E*|k| * 16 < sg rev*((v.A-16*C 3)*D + v.B*k*16))

theorem Sample.sound {v : Sample} {D k : ℤ} {rev : Bool} {x y : ℝ}
    (ha : |x-(v.A-16*C 3:ℤ)| ≤ 32) (hb : |y-v.B| ≤ v.E)
    (hd : 0 < (D:ℝ)) (h : v.accept D k rev) :
    0 < (sg rev:ℝ)*(x*D + y*k*16) := by
  have hh : 32*(D:ℝ)+(v.E:ℝ)*|(k:ℝ)| * 16 <
      (sg rev:ℝ)*(((v.A-16*C 3:ℤ):ℝ)*D + (v.B:ℝ)*k*16) := by
    exact_mod_cast (show 32*D + v.E*|k| * 16 < sg rev*((v.A-16*C 3)*D + v.B*k*16)
      from of_decide_eq_true h)
  have he := mulAbs (sg_abs rev).le (addAbs (mulAbs ha (abs_of_pos hd).le)
    (mulAbs (mulAbs hb (le_refl |(k:ℝ)|)) (abs_of_pos (show (0:ℝ) < 16 by norm_num)).le))
  linarith only [hh,(abs_le.mp he).1]

structure Strip where
  l : ℤ
  r : ℤ

def Strip.Holds (w : Strip) (s : Spec) (t : ℝ) : Prop :=
  0 < (s.unit:ℝ) ∧ (w.l:ℝ) ≤ t*s.unit ∧ t*s.unit ≤ (w.r:ℝ)

def Strip.observe (w : Strip) (s : Spec) (p : Track) (j : ℕ) (rev : Bool) : Bool :=
  let v := p.read s (6*j+3)
  v.accept s.unit w.l rev && v.accept s.unit w.r rev

theorem infer_endpoints {a b l r x : ℝ} (hl : 0 < a+b*l) (hr : 0 < a+b*r)
    (h₁ : l ≤ x) (h₂ : x ≤ r) : 0 < a+b*x := by
  rcases le_total 0 b with h|h
  · exact hl.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left h₁ h) a)
  · exact hr.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left h₂ h) a)

namespace Strip
variable {ρ : ℂ} {w : Strip} {s : Spec} {p : Track} {t : ℝ}
    (h : Compass ρ) (hw : w.Holds s t) (hp : p.lawful)
include h hw hp

theorem decision {j : ℕ} {rev : Bool} (ht : w.observe s p j rev) :
    0 < (sg rev:ℝ)*((ρ^(6*j+3)*p.val s ρ t).re-(ρ^3).re) := by
  let n := 6*j+3
  let x := ((ρ^n*p.pos ρ).re - 16*(ρ^3).re)*H
  let y := (ρ^n*p.off s ρ).re*H
  have he (k : ℤ) (hk : (p.read s n).accept s.unit k rev) :
      0 < (sg rev:ℝ)*x*s.unit+((sg rev:ℝ)*y*16)*k := by
    have hb := Sample.sound (p.errC h s n hp) (p.errB h s n) hw.1 hk
    change 0 < (sg rev:ℝ)*(x*s.unit + y*k*16) at hb
    linarith only [hb]
  obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp ht
  have hb := infer_endpoints (he w.l hl) (he w.r hr) hw.2.1 hw.2.2
  apply pos_of_mul_pos_right _ (show 0 ≤ 16*(H:ℝ)*s.unit from
    (mul_pos (mul_pos (by norm_num) Hpos) hw.1).le)
  change 0 < 16*(H:ℝ)*s.unit * ((sg rev:ℝ)*((ρ^n*p.val s ρ t).re-(ρ^3).re))
  rw [Track.val,mul_add,mul_left_comm (ρ^n) (((1/16:ℝ):ℂ)),mul_left_comm (ρ^n) (t:ℂ),
    add_re,mul_re (_:ℝ),mul_re (t:ℂ),ofReal_re,ofReal_re,ofReal_im,ofReal_im]
  unfold x y at hb
  linarith only [hb]

theorem outside {j : ℕ} (ht : w.observe s p j false) : p.val s ρ t ∉ frame 7 1 := by
  intro he
  have hi := decision h hw hp ht
  simp only [sg,Bool.false_eq_true,↓reduceIte,Int.cast_one,one_mul,sub_pos] at hi
  exact (h.cap he j).not_gt hi

def within (w : Strip) (s : Spec) (p : Track) : Bool :=
  (List.range 7).all fun j => w.observe s p j true

theorem inner (ht : w.within s p) : p.val s ρ t ∈ interior (frame 7 1) := by
  apply h.inside
  intro j
  have hh : w.observe s p j.val true := List.all_eq_true.mp ht j.val (List.mem_range.mpr j.isLt)
  have hi := decision h hw hp hh
  norm_num [sg] at hi
  rw [mul_re]
  exact hi

end Strip
end Hepta.Q42

