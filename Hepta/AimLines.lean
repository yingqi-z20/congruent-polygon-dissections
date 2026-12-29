module
public import Hepta.EncodeFour
public import Hepta.LineProof

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


def plain (p : List ℤ) := Term.num ⟨p,0⟩
def reflected : List ℤ → Term
  | [] => 0
  | a::p => plain [a] + (.root 41 : Term) * reflected p

theorem plain_ev (p : List ℤ) (z : ℂ) (x) : (plain p).ev z x = zval z p := by
  simp [plain,NumK.val,NumK.den]

theorem reflected_ev (p : List ℤ) {z : ℂ} (hz : IsPrimitiveRoot z 42) (x) :
    (reflected p).ev z x = conj (zval z p) := by
  induction p with
  | nil => simp [reflected,zval]
  | cons a l ih =>
    have he : z^41 = conj z := by simpa using invert_pow hz 1
    simp [reflected,plain_ev,zval,he,ih]

def usable (l : Line) := decide (NumK.evalL l.a % 43 ≠ 0)

/-- Cross products with the first non-prescribed translation, including
a real-structure relation for its conjugate. -/
def axis (l : Line) : List Term :=
  [plain l.a * .var 1 - reflected l.a * .var 0,
   plain l.a * .var 2 - plain l.b * .var 0,
   plain l.a * .var 4 - plain l.c * .var 0]

def target (l : Line) := (axis l).map fun f => f*f
def splitTarget (l k : Line) := (axis l).flatMap fun f => (axis k).map fun g => f*g

variable {L : Layout 7} {z : ℂ} {w : Run} {l k : Line}

theorem usable_ne (hz : IsPrimitiveRoot z 42) (h : usable l) : zval z l.a ≠ 0 := by
  apply (NumK.evalL_ok z l.a).ne hz
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
  exact of_decide_eq_true h

theorem real_scale {a t : ℂ} (ha : a≠0) (ht : a*conj t - conj a*t=0) :
    ∃ u : ℝ, t=u*a := by
  have he : conj (t/a) = t/a := by
    rw [map_div₀,div_eq_div_iff (by simpa using ha) ha]
    linear_combination ht
  refine ⟨(t/a).re,?_⟩
  have hr : (((t/a).re:ℝ):ℂ) = t/a := by
    apply Complex.ext
    · rfl
    · have hh := congrArg Complex.im he
      simp only [conj_im] at hh
      rw [ofReal_im]
      linarith
  rw [hr,div_mul_cancel₀ _ ha]

theorem on_axis (h : Pose L z w) (hl : usable l) (hv : Valid z (shifts L) (axis l)) :
    l.realizes L z := by
  simp only [axis,Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.ev_sub,
    Term.ev_mul,plain_ev,reflected_ev _ h.prim,Term.ev_var] at hv
  obtain ⟨h₁,h₂,h₃⟩ := hv
  have ha := usable_ne h.prim hl
  obtain ⟨u,hu⟩ := real_scale (t:=L.f 2 0) ha h₁
  have he (x b : ℂ) (hh : zval z l.a*x-b*L.f 2 0=0) : x=u*b := by
    apply mul_left_cancel₀ ha
    rw [hu] at hh
    linear_combination hh
  refine ⟨u,fun i => ?_⟩
  fin_cases i
  · exact h.zero.trans (by change (0:ℂ) = u*zval z []; simp [zval])
  · exact h.one.trans (by change (0:ℂ) = u*zval z []; simp [zval])
  · exact hu
  · exact he _ _ h₂
  · exact he _ _ h₃

theorem zero_line (h : Pose L z w) (hx : shifts L = 0) (l : Line) : l.realizes L z := by
  refine ⟨0,fun i => ?_⟩
  rw [ofReal_zero,zero_mul]
  fin_cases i
  · exact h.zero
  · exact h.one
  · exact congrFun hx 0
  · exact congrFun hx 2
  · exact congrFun hx 4

theorem hit (h : Pose L z w) (hl : usable l) (hv : Valid z (shifts L) (target l)) :
    l.realizes L z := by
  apply on_axis h hl
  intro f hf
  have hh := hv (f*f) (List.mem_map_of_mem (f:=fun t => t*t) hf)
  rw [Term.ev_mul] at hh
  exact (mul_eq_zero.mp hh).elim id id

theorem hit_two (h : Pose L z w) (hl : usable l) (hk : usable k)
    (hv : Valid z (shifts L) (splitTarget l k)) :
    l.realizes L z ∨ k.realizes L z := by
  by_cases he : Valid z (shifts L) (axis l)
  · exact Or.inl (on_axis h hl he)
  unfold Valid at he
  push Not at he
  obtain ⟨f,hf,hn⟩ := he
  right
  apply on_axis h hk
  intro g hg
  have hh := hv (f*g) (List.mem_flatMap.mpr ⟨f,hf,List.mem_map_of_mem (f:=fun t => f*t) hg⟩)
  rw [Term.ev_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hn

end Hepta.Pack

