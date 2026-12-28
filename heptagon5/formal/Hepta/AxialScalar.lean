module
public import Hepta.AxialLink

@[expose] public section
noncomputable section
namespace Hepta.Pencil
open Complex Jet
open scoped ComplexConjugate

open Module Function

variable {C A a z : ℂ} {m n u v w : Duo}

def channel (m : Duo) (z : ℂ) :=
  z * (z + m false)*conj (sliceDiff m) + (1 + z*conj (m true))*sliceDiff m

def amp (m : Duo) := sliceDiff m * conj (sliceDiff m)

theorem pairRows.response {e} (h : pairRows m v z e) :
    amp m * e = channel m z * (conj (sliceDiff m) * v true) := by
  have he := h false
  rw [Bool.not_false] at he
  rw [amp,channel]
  linear_combination (z+m false)*conj (sliceDiff m) * h.diff - sliceDiff m*conj (sliceDiff m)*he

theorem offset_zero (A : ℂ) {e} (h : pairRows m (offsetDuo A u v) z e) (hu : u=0)
    (hd : sliceDiff m ≠ 0) (hw : conj (sliceDiff m)*offsetDuo A u v true=0) :
    v=0 := by
  have he := h.diff
  have hv := (mul_eq_zero.mp hw).resolve_left (by simpa using hd)
  rw [hv,mul_zero] at he
  have ht := (mul_eq_zero.mp he).resolve_left hd
  simp [offsetDuo,hu] at hv ht
  funext b
  cases b <;> assumption

theorem minor {p q x y k l : ℂ} (he : p*x+q*y=0)
    (h : k*x+l*y=0) (hn : x ≠ 0 ∨ y ≠ 0) :
    k*q-l*p=0 := by
  rcases hn with hn|hn
  · apply (mul_eq_zero.mp (show x * _ = 0 from ?_)).resolve_left hn
    linear_combination q*h-l*he
  apply (mul_eq_zero.mp (show y * _ = 0 from ?_)).resolve_left hn
  linear_combination k*he-p*h

def balance (m n : Duo) (a C A z : ℂ) (u : Duo) :=
  amp m*channel n z*force a (conj C) (conj A) z u -
    amp n*channel m z*force a C A z u

def direction (a z : ℂ) := duo (1+z*conj a) (-(z+a))

theorem scalar (h : (z+a)*u false+(1+z*conj a)*u true=0)
    (hu : u≠0) (ht : balance m n a C A z u = 0) :
    balance m n a C A z (direction a z)=0 := by
  have hn : u false ≠ 0 ∨ u true ≠ 0 := by
    by_contra! he
    exact hu (funext fun b => by cases b; exact he.1;exact he.2)
  let k := amp m*channel n z*(z*conj A-conj C*a)-amp n*channel m z*(z*A-C*a)
  let l := amp m*channel n z*(A-z*C*conj a)-amp n*channel m z*(conj A-z*conj C*conj a)
  have hf (w) : balance m n a C A z w = k*w false+l*w true := by
    simp only [balance,force,k,l,starRingEnd_self_apply]
    ring
  rw [hf] at ht ⊢
  rw [direction,duo_false,duo_true,mul_neg,← sub_eq_add_neg]
  exact minor h ht hn

end Hepta.Pencil

