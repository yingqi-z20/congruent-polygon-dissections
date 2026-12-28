module
public import Hepta.TestX42
public import Hepta.Roster42

/-! The return map for the exceptional orbit. We restrict the source to a
hyperplane and project the target to three coordinates. An invertible
three-by-three minor leaves at most one free coordinate per frequency. -/

@[expose] public section
namespace Hepta.X42

abbrev E := ZMod 7
abbrev K := ZMod 1009

set_option maxRecDepth 4096 in
instance prime1009 : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

def rt (a : E) : K := 105^a.val

theorem primitive : IsPrimitiveRoot (105:K) 7 := by
  apply (IsPrimitiveRoot.iff (by decide : 0 < 7)).mpr
  have ht : ∀ i : Fin 7, 0 < i.val → (105:K)^i.val ≠ 1 := by decide +kernel
  exact ⟨by decide +kernel,fun l hl hk => ht ⟨l,hk⟩ hl⟩

theorem rt_ne (a : E) : rt a ≠ 0 := pow_ne_zero _ (by decide : (105:K) ≠ 0)

@[simp] theorem rt_zero : rt 0 = 1 := by decide

theorem rt_nat (n : ℕ) : rt n = 105 ^ n := by
  rw [rt,ZMod.val_natCast,pow_mod_eq primitive.pow_eq_one]

theorem rt_add (a b : E) : rt (a+b) = rt a * rt b := by
  have h : ((a.val + b.val : ℕ) : E) = a+b := by simp
  rw [← h,rt_nat,pow_add]
  rfl

theorem pair_ne (a b : E) : rt a + rt b ≠ 0 := by
  intro h
  have pow (x : E) : rt x ^ 7 = 1 := by rw [rt,pow_right_comm,primitive.pow_eq_one,one_pow]
  have he := congrArg (fun y => y^7) (eq_neg_of_add_eq_zero_left h)
  rw [(by decide : Odd 7).neg_pow,pow,pow] at he
  exact (by decide : (1:K) ≠ -1) he

def proj (m n : E) (j : ℕ) (a b : E) := m * 3^j * a + n * 5^j * b

def line (w : Six E) (h : E) (j : ℕ) (m n : E) : Line K :=
  let p := proj m n j
  ⟨rt h + rt (p w.a w.b - h), rt (p w.c w.d), rt (p w.e w.f+3*h),
   rt (-h) + rt (p w.b w.a + h),rt (p w.d w.c),rt (p w.f w.e-3*h)⟩

def row (w : Six E) (h : E) (j : ℕ) (m n : E) : Row K :=
  ⟨line w h j m n,line w h (j+3) m n⟩

variable {F : Type} [Field F]

def scale (r : Row F) := r.p.A*r.q.A

def step (r : Row F) (v : V4 F) : V4 F :=
  let y := r.p.U*v.z+r.p.D*v.x+r.p.E*v.y
  let t := r.q.U*v.t+r.q.D*v.y+r.q.E*v.x
  ⟨(r.p.B*y+r.p.C*t-v.x)*r.q.A,
   (r.q.B*t+r.q.C*y-v.y)*r.p.A,
   -scale r*y,-scale r*t⟩

def diff (w v : V4 F) (s : F) : V3 F :=
  let t := w.t-s*v.z
  ⟨w.x-s*v.y+t, w.y-s*v.x+2*t, w.z-s*v.t+3*t⟩

def col (a b c : Row F) (v : V4 F) :=
  diff (step c (step b (step a v))) v (scale a*scale b*scale c)

def det (u v w : V3 F) :=
  u.a*(v.b*w.c-v.c*w.b) + u.b*(v.c*w.a-v.a*w.c) +
  u.c*(v.a*w.b-v.b*w.a)

def minor (a b c : Row F) :=
  det (col a b c ⟨1,0,0,4⟩) (col a b c ⟨0,1,0,5⟩) (col a b c ⟨0,0,1,6⟩)

def good (s : Six E) (p q : E) :=
  ∀ h : E, minor (row s h 0 p q) (row s h 1 p q) (row s h 2 p q) ≠ 0

def V4.blend (a b c : F) (u v w : V4 F) : V4 F :=
  ⟨a*u.x+b*v.x+c*w.x, a*u.y+b*v.y+c*w.y,
   a*u.z+b*v.z+c*w.z, a*u.t+b*v.t+c*w.t⟩

def V3.blend (a b c : F) (u v w : V3 F) : V3 F :=
  ⟨a*u.a+b*v.a+c*w.a, a*u.b+b*v.b+c*w.b, a*u.c+b*v.c+c*w.c⟩

theorem step_blend (r : Row F) (a b c : F) (u v w : V4 F) :
    step r (V4.blend a b c u v w) = V4.blend a b c (step r u) (step r v) (step r w) := by
  simp only [step,V4.blend,V4.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem diff_blend (a b c : F) (u v w x y z : V4 F) (s : F) :
    diff (V4.blend a b c u v w) (V4.blend a b c x y z) s =
    V3.blend a b c (diff u x s) (diff v y s) (diff w z s) := by
  simp only [diff,V4.blend,V3.blend,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem col_blend (r t s : Row F) (a b c : F) (u v w : V4 F) :
    col r t s (V4.blend a b c u v w) =
    V3.blend a b c (col r t s u) (col r t s v) (col r t s w) := by
  simp only [col,step_blend,diff_blend]

theorem independent {a b c : F} {u v w : V3 F} (h : det u v w ≠ 0)
    (h₀ : V3.blend a b c u v w = ⟨0,0,0⟩) : a = 0 ∧ b = 0 ∧ c = 0 := by
  simp only [V3.blend,V3.mk.injEq] at h₀
  obtain ⟨e,f,g⟩ := h₀
  refine ⟨?_,?_,?_⟩ <;> apply (mul_eq_zero.mp (show det u v w * _ = 0 from ?_)).resolve_left h <;>
    unfold det
  · linear_combination (v.b*w.c-v.c*w.b)*e + (v.c*w.a-v.a*w.c)*f + (v.a*w.b-v.b*w.a)*g
  · linear_combination (w.b*u.c-w.c*u.b)*e + (w.c*u.a-w.a*u.c)*f + (w.a*u.b-w.b*u.a)*g
  · linear_combination (u.b*v.c-u.c*v.b)*e + (u.c*v.a-u.a*v.c)*f + (u.a*v.b-u.b*v.a)*g

theorem unique {r t s : Row F} {v : V4 F} (h : minor r t s ≠ 0)
    (he : col r t s v = ⟨0,0,0⟩) (hl : v.t-4*v.x-5*v.y-6*v.z = 0) :
    v = ⟨0,0,0,0⟩ := by
  have ee : v = V4.blend v.x v.y v.z ⟨1,0,0,4⟩ ⟨0,1,0,5⟩ ⟨0,0,1,6⟩ := by
    cases v
    simp [V4.blend] at hl ⊢
    linear_combination hl
  rw [ee,col_blend] at he
  obtain ⟨hx,hy,hz⟩ := independent h he
  rw [ee,hx,hy,hz]
  simp [V4.blend]

end Hepta.X42
