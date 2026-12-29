module
public import Hepta.NoThird
public import Hepta.Checked28

@[expose] public section
namespace Hepta.Q28
open Finset Function

abbrev E := ZMod 7
abbrev K := ZMod 29
instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩

def rt (a : E) : K := 7 ^ a.val

theorem primitive : IsPrimitiveRoot (7:K) 7 := by
  apply (IsPrimitiveRoot.iff (by decide : 0 < 7)).mpr
  refine ⟨by decide,fun i hi hl => ?_⟩
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem rt_ne (a : E) : rt a ≠ 0 := pow_ne_zero _ (by decide : (7:K) ≠ 0)

@[simp] theorem rt_zero : rt 0 = 1 := by decide

theorem rt_nat (n : ℕ) : rt n = 7 ^ n := by
  rw [rt,ZMod.val_natCast,primitive.eq_orderOf,pow_mod_orderOf]

theorem rt_add (a b : E) : rt (a+b) = rt a * rt b := by
  have h : ((a.val + b.val : ℕ) : E) = a+b := by simp
  rw [← h,rt_nat,pow_add]
  rfl

theorem rt_neg (a) : rt (-a) = (rt a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rt_add,neg_add_cancel,rt_zero]

theorem rtN_cast (n) : (rtN n : K) = rt (n : E) := by
  rw [rtN,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,rt,ZMod.val_natCast]

variable {F : Type} [Field F]

def Mat.mul (x y : Mat F) : Mat F :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩

def Mat.tr (x : Mat F) := x.a+x.d
def Mat.det (x : Mat F) := x.a*x.d-x.b*x.c

def Mat.reduce (x : Mat ℕ) : Mat K := ⟨x.a,x.b,x.c,x.d⟩

def make (A U B B' C : F) : Mat F :=
  ⟨U*A-C*C,U*B,-(B'*A),-(B'*B)⟩

def step (x y z t b b' c h : E) : Mat K :=
  make (1+rt (x+h)+rt (y+3*h)) (1+rt (z-h)+rt (t-3*h)) (rt b) (rt b') (rt c)

def product4 (v w x y : Mat F) := (y.mul x).mul (w.mul v)

theorem mulN_cast (x y : Mat ℕ) : (x.mulN y).reduce = x.reduce.mul y.reduce := by
  simp only [Mat.mulN,Mat.mul,Mat.reduce,Nat.cast_mul,Nat.cast_add]

theorem traceN_cast (v w x y) : (traceN v w x y : K) =
    (product4 v.reduce w.reduce x.reduce y.reduce).tr := by
  rw [product4,← mulN_cast,← mulN_cast]
  simp only [traceN,Mat.tr,Mat.mul,Mat.reduce,Nat.cast_add,Nat.cast_mul,add_assoc]

theorem makeN_cast (A U B B' C) :
    (makeN A U B B' C).reduce = make (A:K) U B B' C := by
  simp only [makeN,Mat.reduce,make,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    show (28:K) = -1 by decide,neg_one_mul,sub_eq_add_neg]

theorem stepN_cast (x y z t b b' c h) :
    (stepN x y z t b b' c h).reduce = step x y z t b b' c h := by
  simp only [stepN,makeN_cast,step,Nat.cast_add,Nat.cast_one,rtN_cast,Nat.cast_mul,
    Nat.cast_ofNat,show (6:E) = -1 by decide,show (4:E) = -3 by decide,
    one_mul,neg_mul,sub_eq_add_neg]

structure Data where
  a : E
  b : E
  c : E
  d : E
  e : E
  f : E

namespace Data
variable (p : Data)

def Nonzero := ¬(p.a = 0 ∧ p.b = 0 ∧ p.c = 0 ∧ p.d = 0 ∧ p.e = 0 ∧ p.f = 0)

def path (h : E) :=
  let ⟨a,b,c,d,e,f⟩ := p
  product4
    (step (a+2*b) (c+2*d) (2*a+b) (2*c+d) e (2*e) (3*f) h)
    (step (2*a-b) (2*c-d) (-a+2*b) (-c+2*d) (2*e) (-e) f h)
    (step (-a-2*b) (-c-2*d) (-2*a-b) (-2*c-d) (-e) (-2*e) (-3*f) h)
    (step (-2*a+b) (-2*c+d) (a-2*b) (c-2*d) (-2*e) e (-f) h)

def risks := (univ : Finset (Fin 7)).filter (fun h => (p.path h.val).tr = 2)

theorem raw (h : ℕ) :
    (rawN p.a.val p.b.val p.c.val p.d.val p.e.val p.f.val h : K) = (p.path h).tr := by
  cases p
  simp only [path,rawN,traceN_cast,stepN_cast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    ZMod.natCast_zmod_val,show (6:E) = -1 by decide,show (5:E) = -2 by decide,
    show (4:E) = -3 by decide,one_mul,neg_mul,sub_eq_add_neg]

theorem bad (h : ℕ) : badN p.a.val p.b.val p.c.val p.d.val p.e.val p.f.val h =
    if (p.path h).tr = 2 then 1 else 0 := by
  rw [badN,← p.raw]
  have he (n : ℕ) : (n:K) = 2 ↔ n%29 = 2 := by
    rw [← (ZMod.val_injective 29).eq_iff,ZMod.val_natCast]
    rfl
  simp only [he,beq_iff_eq]

theorem all7_at {f : ℕ → Bool} (h : all7 f = true) (x : E) : f x.val = true := by
  simp only [all7,Bool.and_eq_true] at h
  have hi := x.val_lt
  have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨
    x.val = 5 ∨ x.val = 6 := by omega
  rcases this with e|e|e|e|e|e|e <;> rw [e] <;> tauto

def Canonical :=
  p.a = 1 ∨ p.a = 0 ∧ (p.b = 1 ∨ p.b = 0 ∧ (p.c = 1 ∨ p.c = 0 ∧
    (p.d = 1 ∨ p.d = 0 ∧ (p.e = 1 ∨ p.e = 0 ∧ p.f = 1))))

def dilate (k : E) : Data := ⟨k*p.a, k*p.b, k*p.c, k*p.d, k*p.e, k*p.f⟩

theorem checked_at (hp : p.Canonical) :
    eitherN p.a.val p.b.val p.c.val p.d.val p.e.val p.f.val = true := by
  rcases hp with ha | ⟨ha,hb | ⟨hb,hc | ⟨hc,hd | ⟨hd,he | ⟨he,hf⟩⟩⟩⟩⟩
  · rw [ha]
    exact all7_at (all7_at (all7_at (all7_at (all7_at checkedA p.b) p.c) p.d) p.e) p.f
  · rw [ha,hb]
    exact all7_at (all7_at (all7_at (all7_at checkedB p.c) p.d) p.e) p.f
  · rw [ha,hb,hc]
    exact all7_at (all7_at (all7_at checkedC p.d) p.e) p.f
  · rw [ha,hb,hc,hd]
    exact all7_at (all7_at checkedD p.e) p.f
  · rw [ha,hb,hc,hd,he]
    exact all7_at checkedE p.f
  · rw [ha,hb,hc,hd,he,hf]
    exact checkedF

theorem count_eq :
    p.risks.card = number (badN p.a.val p.b.val p.c.val p.d.val p.e.val p.f.val) := by
  simp only [risks,card_filter,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    number,p.bad,add_zero,add_assoc]
  rfl

theorem two_val (a : E) : ((2:E)*a).val = 2*a.val%7 := by
  rw [show (2:E)*a = ((2*a.val : ℕ) : E) by simp, ZMod.val_natCast]

theorem pick (hp : p.Canonical) : ∃ k : E, k ≠ 0 ∧ (p.dilate k).risks.card ≤ 2 := by
  have hh := p.checked_at hp
  simp only [eitherN,smallN,Bool.or_eq_true,Nat.ble_eq] at hh
  rcases hh with h | h
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [count_eq]
    simpa only [dilate,one_mul] using h
  · refine ⟨2, by decide, ?_⟩
    rw [count_eq]
    simpa only [dilate,two_val] using h

end Data
end Hepta.Q28
