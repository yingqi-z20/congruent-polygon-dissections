module
public import Hepta.GapSeed
public import Hepta.GapData

@[expose] public section
noncomputable section
namespace Hepta.Gap
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42

structure Params where
  x : ℝ
  y : ℝ
  s : ℝ

def coord (v : Params) (p : Site) : ℝ := p.i*v.x+p.j*v.y

def Row.eval (p : Row) (v : Params) : ℝ := p.a*v.x+p.b*v.y+p.c*v.s+p.d

def Row.ok (p : Row) (v : Params) := 0≤p.eval v ∧ (p.strict → 0<p.eval v)

def Satisfies (v : Params) (H : List Row) := ∀ r∈H, Row.ok r v

variable {v : Params} {p q : Row} {H : List Row}

theorem Row.nil_ok : Row.nil.ok v := by simp [ok,eval,nil]

theorem Row.weight_val (p : Row) (v : Params) (n : ℕ) :
    (p.weight n).eval v=n*p.eval v := by
  simp only [weight,eval,Int.cast_mul,Int.cast_natCast]
  ring

theorem Row.ok_weight (h : p.ok v) (n : ℕ) : (p.weight n).ok v := by
  rw [ok,weight_val]
  refine ⟨mul_nonneg (by positivity) h.1,fun hn => ?_⟩
  simp only [weight,Bool.and_eq_true,decide_eq_true_eq] at hn
  exact mul_pos (by exact_mod_cast hn.2) (h.2 hn.1)

theorem Row.ok_plus (h : p.ok v) (g : q.ok v) : (p.plus q).ok v := by
  have he : (p.plus q).eval v=p.eval v+q.eval v := by
    simp only [plus,eval,Int.cast_add]
    ring
  rw [ok,he]
  refine ⟨add_nonneg h.1 g.1,fun hn => ?_⟩
  simp only [plus,Bool.or_eq_true] at hn
  rcases hn with hn|hn
  · exact add_pos_of_pos_of_nonneg (h.2 hn) g.1
  exact add_pos_of_nonneg_of_pos h.1 (g.2 hn)

theorem Satisfies.cons (h : Satisfies v H) (g : p.ok v) : Satisfies v (p::H) :=
  List.forall_mem_cons.mpr ⟨g,h⟩

theorem combine (h : Satisfies v H) (u : SumCode) : (total H u).ok v := by
  induction u with
  | nil => exact Row.nil_ok
  | cons x t ih =>
    rcases x with ⟨i,n⟩
    rw [total]
    refine Row.ok_plus (Row.ok_weight ?_ _) ih
    rw [List.getD_eq_getElem?_getD]
    cases he : H[i]? with
    | none => exact Row.nil_ok
    | some p => exact h p (List.mem_of_getElem? he)

theorem reject (h : p.ok v) (ht : impossible p) : False := by
  simp only [impossible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨ha,hb⟩,hc⟩,ht⟩
  simp [Row.ok,Row.eval,ha,hb,hc] at h
  rcases ht with hd|⟨hd,hs⟩
  · omega
  have := h.2 hs
  omega

theorem unweight (h : p.ok v) {n : ℕ} (ht : bound p n q) : 0≤q.eval v := by
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at ht
  have he := h.1
  rw [ht.2,Row.weight_val] at he
  exact nonneg_of_mul_nonneg_right he (by exact_mod_cast ht.1)

end Hepta.Gap

