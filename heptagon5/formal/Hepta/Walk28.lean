module
public import Hepta.Transfer28

@[expose] public section
namespace Hepta.Q28

/-- The two coordinates after multiplication by the quarter turn, projected
by the functional (x,y) ↦ x + 2 y. -/
def rot (a b : E) : ℕ → E × E
  | 0 => (a,b)
  | n+1 => (-(rot a b n).2,(rot a b n).1)

def proj (a b : E) (j : ℕ) : E := (rot a b j).1 + 2 * (rot a b j).2

theorem proj4 (a b : E) : proj a b 4 = proj a b 0 := by simp [proj,rot]

namespace Data
variable (p : Data) (h : E)

def stride (j : ℕ) :=
  step (proj p.a p.b j) (proj p.c p.d j)
    (proj p.a (-p.b) (j+1)) (proj p.c (-p.d) (j+1))
    (proj p.e 0 j) (proj p.e 0 (j+1)) (proj p.f p.f j) h

def scale (j : ℕ) :=
  rt (proj p.f p.f j + proj p.e 0 (j+1))

def Walk (x y : ℕ → K) :=
  x 4 = x 0 ∧ y 4 = y 0 ∧ ∀ j : ℕ,
    localRows (proj p.a p.b j) (proj p.c p.d j)
      (proj p.a (-p.b) (j+1)) (proj p.c (-p.d) (j+1))
      (proj p.e 0 j) (proj p.e 0 (j+1)) (proj p.f p.f j) h
      (x j) (y j) (x (j+1)) (y (j+1))

theorem scale_cycle : p.scale 0 * p.scale 1 * (p.scale 2 * p.scale 3) = 1 := by
  simp only [scale,← rt_add,proj,rot]
  apply Eq.trans _ rt_zero
  congr 1
  ring

theorem path_eq : p.path h =
    product4 (p.stride h 0) (p.stride h 1) (p.stride h 2) (p.stride h 3) := by
  cases p
  simp only [path,stride,proj,rot]
  congr 2 <;> ring

theorem path_det : (p.path h).det = 1 := by
  rw [path_eq]
  simp only [product4,Mat.det_mul,stride,step_det,← rt_add,proj,rot]
  apply Eq.trans _ rt_zero
  congr 1
  ring

variable {p h} {x y : ℕ → K}

theorem Walk.step_link (hw : p.Walk h x y) (j : ℕ) :
    (p.stride h j).Link (p.scale j) (x j) (y j) (x (j+1)) (y (j+1)) :=
  (hw.2.2 j).link

theorem Walk.close (hw : p.Walk h x y) :
    (p.path h).Link 1 (x 0) (y 0) (x 0) (y 0) := by
  have he := ((hw.step_link 0).next (hw.step_link 1)).next
    ((hw.step_link 2).next (hw.step_link 3))
  rw [scale_cycle,show (3:ℕ)+1=4 from rfl,hw.1,hw.2.1] at he
  rw [path_eq]
  exact he

theorem Walk.zero (hw : p.Walk h x y)
    (hi : (p.path h).tr = 2 → x 0 = 0 ∧ y 0 = 0) (j : ℕ) :
    x j = 0 ∧ y j = 0 := by
  induction j with
  | zero =>
    exact (Classical.em ((p.path h).tr = 2)).elim hi (hw.close.closed (p.path_det h))
  | succ j ih =>
    have hl := hw.step_link j
    rw [ih.1,ih.2] at hl
    exact hl.zero

end Data
end Hepta.Q28

