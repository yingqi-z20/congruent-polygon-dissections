module

public import Poly.HexPlaneFloor

@[expose] public section

/-! Arithmetic of rational lengths whose reduced denominator avoids p.
No completeness or measurability assumptions enter the additive tests. -/

noncomputable section
namespace Poly.HexPair
open HexArrows

def Good (p : ℕ) (x : ℝ) : Prop := ∃ n : ℕ, ¬p ∣ n ∧ OnGrid n x

variable {p n m : ℕ} {x y : ℝ}

theorem rational_of_linear
    (h : ∀ f : ℝ →ₗ[ℚ] ℝ, f 1 ≠ 0 → f x ≠ 0) : ∃ r : ℚ, (r : ℝ) = x := by
  have hm : (1 : ℝ) ∈ Submodule.span ℚ {x} := by
    by_contra he
    obtain ⟨f, hf, hz⟩ := Submodule.exists_le_ker_of_notMem he
    let g := (Algebra.linearMap ℚ ℝ).comp f
    have hg (z : ℝ) : g z = (f z : ℝ) := by simp [g]
    have hx : f x = 0 := hz (Submodule.subset_span (by simp))
    exact h g (by rw [hg]; exact_mod_cast hf) (by rw [hg,hx,Rat.cast_zero])
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  rw [Rat.smul_def] at hr
  exact ⟨r⁻¹,by rw [Rat.cast_inv,inv_eq_of_mul_eq_one_right hr]⟩

theorem onGrid_mul (h : OnGrid n x) (g : OnGrid m y) : OnGrid (n*m) (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,by rw [Nat.cast_mul,mul_mul_mul_comm,ha,hb,Int.cast_mul]⟩

theorem onGrid_scale (m : ℕ) (h : OnGrid n x) : OnGrid (m*n) x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨m*z,by rw [Nat.cast_mul,mul_assoc,hz,Int.cast_mul,Int.cast_natCast]⟩

theorem onGrid_sum {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, OnGrid n (f i)) :
    OnGrid n (∑ i, f i) := by
  choose z hz using h
  refine ⟨∑ i, z i,?_⟩
  rw [Finset.mul_sum,Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hz i

namespace Good
variable (hp : p.Prime)
include hp

theorem one : Good p 1 := ⟨1,hp.not_dvd_one,.one _⟩

theorem add (a : Good p x) (b : Good p y) : Good p (x+y) := by
  obtain ⟨n,hn,ha⟩ := a
  obtain ⟨m,hm,hb⟩ := b
  exact ⟨n*m,mt hp.dvd_mul.mp (not_or.mpr ⟨hn,hm⟩),
    (show OnGrid (n*m) x from mul_comm m n ▸ onGrid_scale m ha).add (onGrid_scale n hb)⟩

theorem sub (a : Good p x) (b : Good p y) : Good p (x-y) := by
  obtain ⟨n,hn,ha⟩ := a
  obtain ⟨m,hm,hb⟩ := b
  exact ⟨n*m,mt hp.dvd_mul.mp (not_or.mpr ⟨hn,hm⟩),
    (show OnGrid (n*m) x from mul_comm m n ▸ onGrid_scale m ha).sub (onGrid_scale n hb)⟩

theorem mul (a : Good p x) (b : Good p y) : Good p (x*y) := by
  obtain ⟨n,hn,ha⟩ := a
  obtain ⟨m,hm,hb⟩ := b
  exact ⟨n*m,mt hp.dvd_mul.mp (not_or.mpr ⟨hn,hm⟩),onGrid_mul ha hb⟩

omit hp in
theorem scale (n : ℕ) (a : Good p x) : Good p (n*x) := by
  obtain ⟨m,hm,z,hz⟩ := a
  exact ⟨m,hm,n*z,by rw [mul_left_comm,hz,Int.cast_mul,Int.cast_natCast]⟩

theorem cancel (h : ¬ p ∣ n) (a : Good p (n*x)) : Good p x := by
  obtain ⟨m,hm,z,hz⟩ := a
  exact ⟨m*n,mt hp.dvd_mul.mp (not_or.mpr ⟨hm,h⟩),z,by rw [Nat.cast_mul,mul_assoc,hz]⟩

theorem count_dvd (h : 3 < p) (eq : (p:ℝ)*x = 3) (a : Good p (n*x)) : p ∣ n := by
  obtain ⟨m,hm,z,hz⟩ := a
  have hd : p ∣ m * n * 3 := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨z,Int.cast_injective (α := ℝ) ?_⟩
    push_cast
    rw [← eq,← hz]
    ring
  have h3 : ¬ p ∣ 3 := fun e => h.not_ge (Nat.le_of_dvd (by decide) e)
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right h3)).resolve_left hm

private theorem bad_rat {r : ℚ} (h : ¬ Good p r) :
    p ∣ r.den ∧ ¬ (p : ℤ) ∣ r.num := by
  have hd : p ∣ r.den := by
    by_contra e
    apply h
    refine ⟨r.den,e,r.num,?_⟩
    rw [Rat.cast_def,mul_div_cancel₀]
    exact_mod_cast r.den_ne_zero
  refine ⟨hd,fun hn => hp.not_dvd_one ?_⟩
  rw [← show r.num.natAbs.gcd r.den = 1 from r.reduced]
  exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp hn) hd

theorem factor (hx : ∃ r : ℚ, (r:ℝ) = x) (hy : ∃ r : ℚ, (r:ℝ) = y)
    (a : Good p (p*(x*y))) : Good p x ∨ Good p y := by
  by_contra! h
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  obtain ⟨hr,hr'⟩ := bad_rat hp h.1
  obtain ⟨hs,hs'⟩ := bad_rat hp h.2
  obtain ⟨n,hn,z,hz⟩ := a
  have eq : (p:ℤ)*(n*r.num*s.num) = z*(r.den*s.den:ℤ) := by
    apply Int.cast_injective (α := ℝ)
    have dr : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have ds : (s.den:ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    push_cast
    rw [← hz,Rat.cast_def,Rat.cast_def]
    field_simp
  have hd : (p:ℤ) ∣ n*r.num*s.num := by
    apply (mul_dvd_mul_iff_left (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).mp
    rw [eq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (Int.natCast_dvd_natCast.mpr hr)
      (Int.natCast_dvd_natCast.mpr hs)) _
  have e {a b : ℤ} (h : (p:ℤ) ∣ a*b) := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h
  exact hn (Int.natCast_dvd_natCast.mp ((e ((e hd).resolve_right hs')).resolve_right hr'))

end Good
end Poly.HexPair
