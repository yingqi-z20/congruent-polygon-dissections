module
public import Hepta.Modes42

/-! Certification of singular blocks over ℂ. Split the 42 monomials
into seven residue classes. Within a class, the ratio is either a
primitive cube root or a primitive sixth root. -/

@[expose] public section
namespace Hepta.Q42

def parity (o : Bool) : ℤ := if o then -1 else 1

def ca (s : ℤ) (n : ℕ) : ℤ := match n with
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => s | 4 => 0 | _ => -s
def cb (s : ℤ) (n : ℕ) : ℤ := match n with
  | 0 => 0 | 1 => 1 | 2 => -s | 3 => 0 | 4 => s | _ => -1

def powerDiff (i k : Step) : ℕ := (i.angle + 41*k.angle)%42

def sgn (i k : Step) : ℤ := if i.rev = k.rev then (if i.rev then -1 else 1) else 0

def five (f : Fin 5 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4

def Run.chk (w : Run) (o : Bool) (c : ℤ → ℕ → ℤ) (r : Fin 7) :=
  five fun i => five fun k =>
    let n := powerDiff (w.atIndex i) (w.atIndex k)
    if n%7 = r.val then sgn (w.atIndex i) (w.atIndex k) * c (parity o) (n/7) else 0

def Run.exact (w : Run) (o : Bool) : Prop :=
  ∀ r, w.chk o ca r = 0 ∧ w.chk o cb r = 0

instance (w : Run) (o : Bool) : Decidable (w.exact o) := by unfold Run.exact; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem exact_table : ∀ w ∈ runs, w.exact w.side ∧ (w.triple = true → w.exact (!w.side)) :=
  by decide +kernel

noncomputable section
open Jet Finset
open scoped ComplexConjugate

variable {x z : ℂ} {o : Bool} {w : Run} {L : Layout 7}

theorem parity_sq (o : Bool) : (parity o : ℂ)^2 = 1 := by cases o <;> norm_num [parity]

theorem powers {j : ℕ} (hz : IsPrimitiveRoot z 42) (hm : mainFreq o j = true) :
    (z^j)^21 = (parity o : ℂ) ∧ (z^j)^14 ≠ 1 := by
  simp only [mainFreq,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hm
  have he : z^21 = -1 := by
    have h : (z^21)^2 = 1 := by rw [← pow_mul,hz.pow_eq_one]
    exact (sq_eq_one_iff.mp h).resolve_left (by rw [hz.pow_eq_one_iff_dvd]; decide)
  constructor
  · rw [← pow_mul,Nat.mul_comm,pow_mul,he,← hm.2,← pow_mod_eq (by norm_num : (-1:ℂ)^2 = 1) j]
    rcases show j%2 = 0 ∨ j%2 = 1 by omega with h|h <;> norm_num [h,parity]
  · rw [ne_eq,← pow_mul,hz.pow_eq_one_iff_dvd]
    omega

theorem sq_seven (h : x^21 = (parity o:ℂ)) (hne : x^14 ≠ 1) :
    (x^7)^2 = -1 - (parity o:ℂ)*x^7 := by
  have hs : (x^7)^3 = (parity o:ℂ) := by rw [← pow_mul]; exact h
  have hsub : x^7 ≠ (parity o:ℂ) := by
    intro he
    apply hne
    rw [show 14 = 7*2 by rfl,pow_mul,he,parity_sq]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x^7 - (parity o:ℂ)) *
      ((x^7)^2 - (-1 - (parity o:ℂ)*x^7)) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hsub)
  linear_combination hs - x^7 * parity_sq o

theorem coefficient (h : x^21 = (parity o:ℂ)) (hne : x^14 ≠ 1)
    (n : ℕ) (hn : n < 6) : (x^7)^n = (ca (parity o) n:ℂ) + (cb (parity o) n:ℂ) * x^7 := by
  have hq := sq_seven h hne
  have h₃ : (x^7)^3 = (parity o:ℂ) := by rw [← pow_mul]; exact h
  have h₄ : (x^7)^4 = (parity o:ℂ)*x^7 := by rw [pow_succ _ 3,h₃]
  have h₅ : (x^7)^5 = -(parity o:ℂ) - x^7 := by
    rw [show 5 = 3+2 by rfl,pow_add,h₃,hq]
    linear_combination -x^7 * parity_sq o
  interval_cases n <;> norm_num [ca,cb,hq,h₃,h₄,h₅,sub_eq_add_neg]

theorem five_eq (f) : five f = ∑ i, f i := by
  simp [five,Fin.sum_univ_succ,add_assoc]

def partAt (r : Fin 7) (c : ℤ → ℕ → ℤ) (o : Bool) (i k : Step) : ℤ :=
  if powerDiff i k%7 = r.val then sgn i k * c (parity o) (powerDiff i k/7) else 0

theorem term_split (h : x^21 = (parity o:ℂ)) (hne : x^14 ≠ 1) (i k : Step) :
    (sgn i k : ℂ) * x ^ powerDiff i k =
    ∑ r : Fin 7, x ^ r.val * ((partAt r ca o i k:ℂ) + (partAt r cb o i k:ℂ) * x^7) := by
  let n := powerDiff i k
  let r : Fin 7 := ⟨n%7,Nat.mod_lt _ (by decide)⟩
  rw [Finset.sum_eq_single r]
  · have hn : n < 42 := Nat.mod_lt _ (by decide)
    have he : x^n = x^r.val * (x^7)^(n/7) := by
      rw [← pow_mul,← pow_add]
      exact congrArg (x^·) (Nat.mod_add_div _ _).symm
    change (sgn i k:ℂ)*x^n = _
    rw [he,coefficient h hne _ (by omega)]
    simp only [partAt,show powerDiff i k = n by rfl,show n%7 = r.val by rfl,
      ite_true,Int.cast_mul]
    ring
  · intro b _ hb
    have hd : powerDiff i k%7 ≠ b.val := fun e => hb (Fin.ext e.symm)
    simp [partAt,hd]
  simp

theorem Run.checked {w : Run} (hw : w.exact o) (h : x^21 = (parity o:ℂ)) (hne : x^14 ≠ 1) :
    ∑ i, ∑ k, (sgn (w.atIndex i) (w.atIndex k):ℂ) *
        x ^ powerDiff (w.atIndex i) (w.atIndex k) = 0 := by
  have he (r : Fin 7) (c : ℤ → ℕ → ℤ) :
      (w.chk o c r:ℂ) = ∑ i, ∑ k, (partAt r c o (w.atIndex i) (w.atIndex k):ℂ) := by
    simp only [chk,five_eq,Int.cast_sum,partAt]
  simp_rw [term_split h hne]
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  simp only [← mul_sum,sum_add_distrib,← sum_mul,← he,(hw r).1,(hw r).2,
    Int.cast_zero,zero_mul,zero_add,mul_zero]

theorem Pose.det_formula (h : Pose L z w) (j : ℕ) :
    (h.diag.base j).det = ∑ i, ∑ k, (sgn (w.atIndex i) (w.atIndex k):ℂ) *
        (z^j) ^ powerDiff (w.atIndex i) (w.atIndex k) := by
  have hx : (z^j)^42 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,h.prim.pow_eq_one,one_pow]
  rw [h.base_eq,Panel.det]
  simp only [Run.conj_eval w h.prim]
  simp only [Run.eval,sum_mul,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [powerDiff,pow_mod_eq hx,pow_add,pow_mul (z^j),Nat.mul_comm 41 j,pow_mul z j]
  unfold sgn
  cases (w.atIndex i).rev <;> cases (w.atIndex k).rev <;> simp

theorem Pose.singular (h : Pose L z w) (hw : w ∈ runs) {j : ℕ}
    (hj : mainFreq w.side j = true) : (h.diag.base j).det = 0 := by
  obtain ⟨ha,hb⟩ := powers h.prim hj
  rw [h.det_formula]
  exact Run.checked (exact_table w hw).1 ha hb

end
end Hepta.Q42

