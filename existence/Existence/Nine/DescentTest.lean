module

public import Existence.Nine.Generic
public import Existence.Nine.DescentCover

/-! Check a word of alternating labels on a closed triangle. We test the
three vertices against every defining half-plane, with a common witness
for the inner hole. The squared-distance drop is also an affine test. -/

@[expose] public section

namespace Existence.Nine.Descent
open Complex

def verts (a b c : Z6) (f : Z6 → Bool) : Bool := f a && f b && f c

def shell (a b c d : Z6) (w : ℕ) : Bool :=
  Table.allBelow (fun k => verts a b c fun z =>
    Z6.nonnegTest ((Z6.rot k (z.add d)).add (Table.Cz.smul w))) 9

def target (a b c d : Z6) (k : ℕ) : Bool :=
  shell a b c d 16 && Nat.blt k 9 &&
    verts a b c (fun z =>
      Z6.nonnegTest ((Z6.rot k (z.add d)).sub (Table.Cz.smul 8)))

def sq (z : Z6) := z.mul z.bar

def dropOK (a b c d : Z6) : Bool :=
  verts a b c fun z =>
    Z6.nonnegTest ((((sq z).sub (sq (z.add d))).smul 1000).sub (Z6.one.smul 20736))

def vec (i : ℕ) : Z6 := (Table.labelV i).smul 8

/-- A triple (i,j,k) is forward label i, reverse label j, and a separating
normal k for the intermediate target. -/
abbrev Leg := ℕ × ℕ × ℕ

def ok (a b c : Z6) : Z6 → ℕ → List Leg → Bool
  | d, _, [] => dropOK a b c d
  | d, s, (i,j,k) :: r =>
    let u := d.add (vec i)
    let v := u.sub (vec j)
    Nat.blt i 18 && Nat.blt j 18 && Nat.beq (i % 3) s &&
      target a b c u k && shell a b c v 8 && ok a b c v (j % 3) r

theorem verts_at {a b c : Z6} {f : Z6 → Bool} {p : ℂ → Prop}
    (h : verts a b c f = true) (g : ∀ z, f z = true → p (pt z)) :
    p (pt a) ∧ p (pt b) ∧ p (pt c) := by
  simp only [verts, Bool.and_eq_true] at h
  exact ⟨g _ h.1.1,g _ h.1.2,g _ h.2⟩

theorem allBelow_at {n : ℕ} {f : ℕ → Bool} (h : Table.allBelow f n = true)
    (k : ℕ) (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Table.allBelow,Bool.and_eq_true] at h
    by_cases hn : k = n
    · rw [hn]; exact h.2
    · exact ih h.1 (by omega)

variable {a b c d : Z6} {x : ℂ}

theorem affine (hx : InTri (pt a) (pt b) (pt c) x) (u v : ℂ) (l : ℝ)
    (h : (l ≤ (u * (pt a + v)).re) ∧ (l ≤ (u * (pt b + v)).re) ∧
      (l ≤ (u * (pt c + v)).re)) :
    l ≤ (u * (x + v)).re := by
  obtain ⟨r,s,t,hr,hs,ht,he,rfl⟩ := hx
  have he' : (r:ℂ) + s + t = 1 := by exact_mod_cast he
  have hmul : u * ((r:ℂ) * pt a + s * pt b + t * pt c + v) =
      r * (u * (pt a + v)) + s * (u * (pt b + v)) + t * (u * (pt c + v)) := by
    linear_combination -u * v * he'
  rw [hmul,add_re,add_re,re_ofReal_mul,re_ofReal_mul,re_ofReal_mul]
  calc
    l = r*l + s*l + t*l := by linear_combination -l * he
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.1 hr)
      (mul_le_mul_of_nonneg_left h.2.1 hs)) (mul_le_mul_of_nonneg_left h.2.2 ht)


theorem pt_add (z w : Z6) : pt (z.add w) = pt z + pt w := by
  rw [pt,pt,pt,Z6.eval_add,add_div]

theorem pt_sub (z w : Z6) : pt (z.sub w) = pt z - pt w := by
  rw [pt,pt,pt,Z6.eval_sub,sub_div]

theorem pt_proj (k : ℕ) (z d : Z6) :
    (U^k * (pt z + pt d)).re = (U^k * (z.eval + d.eval)).re / 144 := by
  rw [pt,pt,← add_div,← mul_div_assoc,div_ofNat_re]

theorem shell_at {w : ℕ} (h : shell a b c d w = true)
    (hx : InTri (pt a) (pt b) (pt c) x) (k : ℕ) (hk : k < 9) :
    -((w : ℝ) * cr / 8) ≤ (U^k * (x + pt d)).re := by
  apply affine hx
  apply verts_at (p := fun y => -((w : ℝ) * cr / 8) ≤ (U^k * (y + pt d)).re)
    (allBelow_at h k hk)
  intro z hz
  have h' := Z6.re_nonneg hz
  rw [Z6.eval_add,Z6.eval_rot,Z6.eval_add,Z6.eval_smul,Cz_eval,add_re] at h'
  have eq : (((w:ℂ) * (18 * cr))).re = (w:ℝ) * (18 * cr) := by
    norm_num [mul_re,mul_im]
  rw [eq] at h'
  rw [pt_proj]
  linarith

theorem target_at {k : ℕ} (h : target a b c d k = true)
    (hx : InTri (pt a) (pt b) (pt c) x) : x + pt d ∈ Y := by
  simp only [target,Bool.and_eq_true,Nat.blt_eq] at h
  refine ⟨fun j hj => ?_,k,h.1.2,?_⟩
  · have hm := shell_at h.1.1 hx j hj
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  apply affine hx
  apply verts_at (p := fun y => cr ≤ (U^k * (y + pt d)).re) h.2
  intro z hz
  have h' := Z6.re_nonneg hz
  rw [Z6.eval_sub,Z6.eval_rot,Z6.eval_add,Z6.eval_smul,Cz_eval,sub_re] at h'
  have eq : ((((8:ℕ):ℂ) * (18 * cr))).re = 8 * (18 * cr) := by
    norm_num [mul_re,mul_im]
  rw [eq] at h'
  rw [pt_proj]
  linarith

theorem sq_pt (z : Z6) :
    (sq z).eval.re = 20736 * ‖pt z‖ ^ 2 := by
  rw [sq, Z6.eval_mul, Z6.eval_bar, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq, pt,
    norm_div]
  norm_num
  ring

theorem drop_iff (x v : ℂ) :
    ‖x + v‖^2 + 1/1000 ≤ ‖x‖^2 ↔
      (‖v‖^2 + 1/1000)/2 ≤ (-((starRingEnd ℂ) v) * (x+0)).re := by
  rw [← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq,
    add_zero, neg_mul, neg_re]
  simp only [mul_re, conj_re, conj_im]
  constructor <;> intro h <;> linarith

theorem drop_at (h : dropOK a b c d = true)
    (hx : InTri (pt a) (pt b) (pt c) x) :
    ‖x + pt d‖ ^ 2 + 1/1000 ≤ ‖x‖ ^ 2 := by
  rw [drop_iff]
  apply affine hx
  apply verts_at (p := fun y => (‖pt d‖^2 + 1/1000)/2 ≤
    (-((starRingEnd ℂ) (pt d)) * (y+0)).re) h
  intro z hz
  rw [← drop_iff]
  have h' := Z6.re_nonneg hz
  rw [Z6.eval_sub, Z6.eval_smul, Z6.eval_sub, Z6.eval_smul, Z6.eval_one, sub_re] at h'
  norm_num [sub_re, mul_re] at h'
  rw [sq_pt, sq_pt, pt_add] at h'
  linarith

end Existence.Nine.Descent
