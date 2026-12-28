module
public import Hepta.Sparse43

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


structure Grid where
  n : ℕ
  keys : ℕ
  modulus : ℕ
  table : ℕ

namespace Grid

def code (g : Grid) (j : ℕ) : ℕ := (g.keys >>> (24*j))%16777216
def index (g : Grid) (k : ℕ) : ℕ := (g.table >>> (10*(k%g.modulus)))%1024
def found (g : Grid) (k : ℕ) : Bool :=
  let i := g.index k
  decide (i < g.n) && (g.code i == k)

structure Result where
  p : ℕ
  size : ℕ
  ok : Bool

def emit (g : Grid) (w : ℕ) : Sparse → Result
  | [] => ⟨0,0,true⟩
  | (k,u)::p =>
    let r := emit g w p
    let c := u%43
    ⟨c*base^(g.index (w*k)) + r.p, c+r.size,g.found (w*k) && r.ok⟩

def checked (r : Result) := r.ok && decide (r.size ≤ 65535)

variable {A : Type*} [CommRing A] [Algebra ℂ A] {z : ℂ} {x : Fin 6 → ℂ} {y : Fin 6 → A}
    {a : ℂ} {b : A} {p : Sparse} {g : Grid} {w : ℕ}

noncomputable def diff (g : Grid) (x : Fin 6 → ℂ) (y : Fin 6 → A) (f : A →ₗ[ℂ] ℂ) :
    Fin g.n → ℂ := fun j => mon x (g.code j.val) - f (mon y (g.code j.val))

theorem get (z : ℂ) (x : Fin 6 → ℂ) (y : Fin 6 → A) (f : A →ₗ[ℂ] ℂ) (h : g.found w) :
    Row z (g.diff x y f) (base^(g.index w)) (mon x w - f (mon y w)) := by
  simp only [found,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hh := Row.unit z (g.diff x y f) ⟨g.index w,h.1⟩
  simpa only [diff,h.2] using hh

theorem emit_ok (hp : Pairing z x y p a b) (hw : w ≠ 0) (f : A →ₗ[ℂ] ℂ)
    (ho : (g.emit w p).ok) (hs : (g.emit w p).size ≤ 65535) :
    Row z (g.diff x y f) (g.emit w p).p (mon x w*a - f (mon y w*b)) ∧
      Bounded (g.emit w p).p (g.emit w p).size := by
  induction hp with
  | nil =>
    simp only [mul_zero,map_zero,sub_zero,emit]
    exact ⟨Row.zero z _,by simp [Bounded,atPos]⟩
  | @step k u c a b p hk hc hp ih =>
    simp only [emit,Bool.and_eq_true] at ho hs ⊢
    obtain ⟨h₁,h₂⟩ := ih ho.2 (by omega)
    have h₃ : Red z c (↑(u%43)) := by rw [ZMod.natCast_mod]; exact hc
    have hm : u%43*1 < base := by rw [mul_one]; unfold base; omega
    have ha : u%43*1+(g.emit w p).size < base := by rw [mul_one]; exact hs.trans_lt (by decide)
    have h₄ := bound_power (g.index (w*k))
    refine ⟨?_,by simpa only [mul_one] using (h₄.times hm).plus h₂ ha⟩
    have hr := ((get z x y f ho.1).mul h₃ h₄ hm).add h₁ (h₄.times hm) h₂ ha
    convert hr using 1
    rw [mon_mul x hw hk,mon_mul y hw hk,mul_add,mul_add,map_add,
      show mon y w*(algebraMap ℂ A c*mon y k) = c • (mon y w*mon y k) by
        rw [Algebra.smul_def]; ring,map_smul,smul_eq_mul]
    ring

theorem from_eq (hp : Pairing z x y p 0 0) (hw : w ≠ 0) (f : A →ₗ[ℂ] ℂ)
    (ho : checked (g.emit w p)) :
    Row z (g.diff x y f) (g.emit w p).p 0 ∧ Bounded (g.emit w p).p 65535 := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨h,h'⟩ := emit_ok hp hw f ho.1 ho.2
  exact ⟨by simpa using h,fun i => (h' i).trans ho.2⟩

theorem vanish {f : A →ₗ[ℂ] ℂ} (hd : g.diff x y f = 0) (hp : Pairing z x y p a 0)
    (hw : w ≠ 0) (hm : mon x w ≠ 0) (ho : checked (g.emit w p)) : a=0 := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨⟨r,_,hr⟩,_⟩ := emit_ok hp hw f ho.1 ho.2
  rw [hd] at hr
  simp [hm] at hr
  exact hr

end Grid
end Hepta.Pack

