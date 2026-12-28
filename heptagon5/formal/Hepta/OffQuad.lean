module
public import Hepta.OffChord

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Dual

/-- A degree-two Bernstein form. The middle coefficient includes the factor 2. -/
structure Quad where
  l : Row
  m : Row
  r : Row
  deriving Repr

namespace Quad
def zero : Quad := ⟨.zero,.zero,.zero⟩
def add (q r : Quad) : Quad := ⟨q.l.add r.l,q.m.add r.m,q.r.add r.r⟩
def val (q : Quad) (t : Param4) (p : ℝ) :=
  (1-p)^2*q.l.val t + (1-p)*p*q.m.val t + p^2*q.r.val t
def test (l m r : ℤ) := decide (0<l ∧ 0<r ∧ (0≤m ∨ m*m<4*l*r))
def pass (q : Quad) := test q.l.floor q.m.floor q.r.floor

def term (v : Chord) (a b : ℕ) : Quad :=
  ⟨v.a.times a,(v.a.times b).add (v.b.times a),v.b.times b⟩

theorem val_add (a b : Quad) (t : Param4) (p : ℝ) :
    (a.add b).val t p=a.val t p+b.val t p := by
  simp only [add,val,Row.add_val]
  ring

theorem factor (v : Chord) (a b : ℕ) (t : Param4) (p : ℝ) :
    (term v a b).val t p = ((1-p)*a+p*b)*v.val t p := by
  simp only [term,val,Row.add_val,Row.times_val,Chord.val]
  ring

theorem term_ok {v : Chord} (a b : ℕ) {t : Param4} {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (hv : v.val t p ≤ 0) : (term v a b).val t p ≤ 0 := by
  rw [factor]
  have := sub_nonneg.mpr hp'
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hv

theorem positive {l m r : ℝ} (hl : 0<l) (hr : 0<r) (h : 0≤m ∨ m*m<4*l*r)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    0 < (1-p)^2*l+(1-p)*p*m+p^2*r := by
  rcases hp.eq_or_lt with hh|hp
  · rw [← hh]; simpa using hl
  rcases h with hm|hm
  · have := sub_nonneg.mpr hp'
    positivity
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*l by positivity)
  rw [show 4*l*((1-p)^2*l+(1-p)*p*m+p^2*r)=
    (2*l*(1-p)+p*m)^2+p^2*(4*l*r-m*m) by ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sub_pos.mpr hm))

theorem pass_ok {q : Quad} {t : Param4} (h : Narrow t) {p : ℝ}
    (hp : 0≤p) (hp' : p≤1) (hq : q.pass) : 0 < q.val t p := by
  simp only [pass,test,decide_eq_true_eq] at hq
  have hm : 0≤(q.m.floor:ℝ) ∨ (q.m.floor:ℝ)*q.m.floor<4*(q.l.floor:ℝ)*q.r.floor := by
    exact_mod_cast hq.2.2
  have ha := positive (by exact_mod_cast hq.1) (by exact_mod_cast hq.2.1) hm hp hp'
  have hb := mul_le_mul_of_nonneg_left (Row.floor_ok h q.l) (sq_nonneg (1-p))
  have hc := mul_le_mul_of_nonneg_left (Row.floor_ok h q.m) (mul_nonneg (sub_nonneg.mpr hp') hp)
  have hd := mul_le_mul_of_nonneg_left (Row.floor_ok h q.r) (sq_nonneg p)
  unfold val
  linarith only [ha,hb,hc,hd]

end Quad

structure Term where
  i : ℕ
  a : ℕ
  b : ℕ
  deriving Repr

abbrev Ray := List Term

def sum (H : List Chord) : Ray → Quad
  | [] => .zero
  | u::us =>
    match H[u.i]? with
    | none => sum H us
    | some v => (Quad.term v u.a u.b).add (sum H us)

theorem sum_ok {H : List Chord} {t : Param4} {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (h : ∀ v ∈ H, v.val t p ≤ 0) (u : Ray) : (sum H u).val t p ≤ 0 := by
  induction u with
  | nil => simp [sum,Quad.zero,Quad.val,Row.zero,Row.val]
  | cons v u ih =>
    rw [sum]
    split
    · exact ih
    · rename_i w he
      rw [Quad.val_add]
      exact add_nonpos (Quad.term_ok _ _ hp hp' (h w (List.mem_of_getElem? he))) ih

theorem reject {H : List Chord} {t : Param4} (hn : Narrow t) {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (h : ∀ v ∈ H, v.val t p ≤ 0) {u : Ray} (hu : (sum H u).pass) : False :=
  (Quad.pass_ok hn hp hp' hu).not_ge (sum_ok hp hp' h u)

end Dual
end Hepta.Offset

