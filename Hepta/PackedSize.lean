module
public import Hepta.PackedSum

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

set_option maxHeartbeats 2000000

/-- The rounding budget also bounds the absolute sizes of ALL coefficients,
    regardless of the length, signs or exponents of a path. -/
structure Capped (v : Form) : Prop where
  err : 0 ≤ v.err
  a : |v.a| ≤ v.err*10000000004
  c : |v.c| ≤ v.err*10000000004
  x : |v.x| ≤ v.err*10000000004
  y : |v.y| ≤ v.err*10000000004
  e : |v.e| ≤ v.err*10000000004

namespace Capped
variable {v w : Form}

theorem neg (h : Capped v) : Capped v.flip := by
  constructor <;> simp only [Form.flip,abs_neg]
  exact h.err
  exact h.a
  exact h.c
  exact h.x
  exact h.y
  exact h.e

theorem add (hv : Capped v) (hw : Capped w) : Capped (v.add w) := by
  have h {x y : ℤ} (hx : |x| ≤ v.err*10000000004) (hy : |y| ≤ w.err*10000000004) :
      |x+y| ≤ (v.err+w.err)*10000000004 := by
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  exact ⟨add_nonneg hv.err hw.err,h hv.a hw.a,h hv.c hw.c,h hv.x hw.x,h hv.y hw.y,h hv.e hw.e⟩

theorem level : Capped Offset.level := by
  constructor <;> decide +kernel

theorem bound (h : Capped v) (f : ℤ) {m : ℕ} (hm : v.err=m) :
    Bound (m*10000000008+f.natAbs) (reduce v f) := by
  have r : ((m*10000000008+f.natAbs:ℕ):ℤ)=v.err*10000000008 + |f| := by
    simp only [Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat,Int.natCast_natAbs,hm]
  have h₀ := h.err
  constructor <;> rw [r] <;> simp only [reduce]
  · have hf := abs_sub (v.a-v.err) f
    have ha := abs_sub v.a v.err
    rw [abs_of_nonneg h₀] at ha
    linarith only [h₀,h.a,ha,hf]
  · linarith only [h.c,h₀,abs_nonneg f]
  · linarith only [h.x,h₀,abs_nonneg f]
  · linarith only [h.y,h₀,abs_nonneg f]
  · linarith only [h.e,h₀,abs_nonneg f]

variable {ρ : ℂ} (h : Compass ρ)
include h

theorem proj (x j : ℤ) (n : ℕ) : |project x j n| ≤ 10000000004 := by
  let z := ρ^n*unit ρ (eval x)^j
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_mul,h.un,norm_zpow,unit_one h,one_zpow,one_mul]
  have hr : |z.re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hz
  have hp : |z.re*(H:ℝ)-(project x j n:ℝ)| ≤ 4 := project_ok h x j n
  rw [H] at hp
  push_cast at hp
  have hv : |(project x j n:ℝ)| ≤ 10000000004 := by
    rw [abs_le] at hr hp ⊢
    constructor <;> linarith
  exact_mod_cast hv

theorem start (x j : ℤ) (i a n : ℕ) (ha : good a) : Capped (first x j i a n) := by
  obtain ⟨hp,hq,hr⟩ := factors ha
  let z := A0 a * project x j (n+6*i)
  let w := A1 a * project x j (n+(6*i+6))
  have hz : |z| ≤ A0 a * 10000000004 := by
    unfold z
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (proj h _ _ _) hp
  have hw : |w| ≤ A1 a * 10000000004 := by
    unfold w
    rw [abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (proj h _ _ _) hq
  constructor <;> simp only [first] <;> try decide +kernel
  change |z+w| ≤ _
  linarith only [hz,hw,hr,abs_add_le z w]

theorem move (x j : ℤ) (b : Part) (n : ℕ) : Capped (plus x j b n) := by
  have hp := abs_le.mp (proj h x j n)
  have hq := abs_le.mp (proj h x j (n+7))
  have hr := abs_le.mp (proj h x j (n+35))
  cases b <;> constructor <;> simp only [plus] <;> try decide +kernel
  all_goals rw [abs_le]; constructor <;> linarith only [hp,hq,hr]

theorem read (r : Cord) (hv : r.valid) (x j : ℤ) (n : ℕ) :
    Capped (r.read x n j) := by
  induction r generalizing n j with
  | seed i a => exact start h _ _ _ _ _ hv
  | roll s r ih => rw [Cord.read]; exact ih hv _ _
  | tilt k r ih => rw [Cord.read]; exact ih hv _ _
  | move b neg r ih =>
    rw [Cord.read]
    apply add (ih hv j n)
    split
    · exact (move h _ _ _ _).neg
    exact move h _ _ _ _

theorem upper (r : Cord) (hv : r.valid) (x : ℤ) (k : ℕ) :
    Capped (r.upper x k) :=
  (read h r hv _ _ _).add level.neg

end Capped

end Hepta.Offset.Dual.Packed
