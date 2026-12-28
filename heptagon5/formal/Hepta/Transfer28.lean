module
public import Hepta.Interpret28

@[expose] public section
namespace Hepta.Q28

variable {F : Type} [Field F]

/-- A two-dimensional linear relation with a nonzero normalizing factor. -/
structure Mat.Link (M : Mat F) (l x y z t : F) : Prop where
  nz : l ≠ 0
  first : M.a*x+M.b*y = l*z
  second : M.c*x+M.d*y = l*t

namespace Mat
variable {M N : Mat F} {l k x y z t u v : F}

theorem det_mul (M N : Mat F) : (M.mul N).det = M.det*N.det := by
  simp only [det,mul]
  ring

theorem Link.next (h : M.Link l x y z t) (g : N.Link k z t u v) :
    (N.mul M).Link (l*k) x y u v := by
  refine ⟨mul_ne_zero h.nz g.nz,?_,?_⟩
  · simp only [mul]
    linear_combination N.a*h.first + N.b*h.second + l*g.first
  · simp only [mul]
    linear_combination N.c*h.first + N.d*h.second + l*g.second

theorem Link.zero (h : M.Link l 0 0 z t) : z = 0 ∧ t = 0 := by
  exact ⟨(mul_eq_zero.mp (by simpa using h.first.symm : l*z = 0)).resolve_left h.nz,
    (mul_eq_zero.mp (by simpa using h.second.symm : l*t = 0)).resolve_left h.nz⟩

/-- A nontrivial fixed vector of a matrix of determinant one forces trace two. -/
theorem Link.closed (h : M.Link 1 x y x y) (hd : M.det = 1) (ht : M.tr ≠ 2) :
    x = 0 ∧ y = 0 := by
  have hn : 2-M.tr ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  unfold tr at hn
  unfold det at hd
  constructor
  · apply (mul_eq_zero.mp (show (2-(M.a+M.d))*x=0 by
      linear_combination (M.d-1)*h.first - M.b*h.second - x*hd)).resolve_left hn
  · apply (mul_eq_zero.mp (show (2-(M.a+M.d))*y=0 by
      linear_combination (M.a-1)*h.second - M.c*h.first - y*hd)).resolve_left hn

end Mat

theorem make_det (A U B B' C : F) : (make A U B B' C).det = C*B'*(C*B) := by
  simp only [Mat.det,make]
  ring

theorem make_link {A U B B' C x y z t : F} (hb : B' ≠ 0) (hc : C ≠ 0)
    (h : A*x+B*y+C*t = 0) (h' : U*t+B'*z+C*x = 0) :
    (make A U B B' C).Link (C*B') x y z t := by
  refine ⟨mul_ne_zero hc hb,?_,?_⟩
  · simp only [make]
    linear_combination U*h - C*h'
  · simp only [make]
    linear_combination -B'*h

/-- Two consecutive rows on the cyclic chain. -/
def localRows (a b c d e e' f h : E) (x y z t : K) :=
  (1+rt (a+h)+rt (b+3*h))*x + rt e*y + rt f*t = 0 ∧
  (1+rt (c-h)+rt (d-3*h))*t + rt e'*z + rt f*x = 0

theorem localRows.link {a b c d e e' f h : E} {x y z t : K}
    (h₀ : localRows a b c d e e' f h x y z t) :
    (step a b c d e e' f h).Link (rt (f+e')) x y z t := by
  rw [rt_add]
  exact make_link (rt_ne _) (rt_ne _) h₀.1 h₀.2

theorem step_det (a b c d e e' f h) :
    (step a b c d e e' f h).det = rt (f+e'+(f+e)) := by
  rw [step,make_det,rt_add,rt_add,rt_add]

end Hepta.Q28

