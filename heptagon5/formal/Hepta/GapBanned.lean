module
public import Hepta.GapLamps

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

theorem zpower_swap (z : Circle) (u : ℤ) (v : ℕ) : (z^u)^v=(z^v)^u := by
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]

theorem phase_dvd {i j : ℤ} (he : M.a^i*M.b^j=1) : (M.F.d:ℤ) ∣ i-j := by
  have h := congrArg (fun x : Circle => x^M.F.r) he
  have hb := M.bend_phase
  rw [bend,mul_pow] at hb
  have ha := eq_inv_of_mul_eq_one_right hb
  apply (M.phase_root.zpow_eq_one_iff_dvd _).mp
  rw [mul_pow,one_pow,zpower_swap,zpower_swap,ha,inv_zpow,← zpow_sub] at h
  exact h

theorem zabs {z : Circle} {i : ℤ} (he : z^i=1) : z^i.natAbs=1 := by
  rw [← zpow_natCast,Int.natCast_natAbs]
  rcases le_total 0 i with hi|hi
  · rwa [abs_of_nonneg hi]
  rw [abs_of_nonpos hi,zpow_neg,he,inv_one]

theorem swap_not_ap (hn : ¬M.AP) : ¬M.swap.AP := by
  rintro (h|⟨h,he⟩)
  · exact hn (.inl ((mul_comm M.a M.b).trans h))
  exact hn (.inr ⟨h,he.symm⟩)

theorem curve_avoid (hr : M.rev=false) (hn : ¬M.AP)
    (d : ℕ) (hp : 1≤d) (hl : d≤3) : (M.b/M.a^2)^d≠1 := by
  by_cases hd : d=1
  · rw [hd,pow_one]
    exact fun he => hn (.inr ⟨hr,.inl (div_eq_one.mp he).symm⟩)
  exact M.curve_long hr hn (by omega)

theorem no_curve (hr : M.rev=false) (hn : ¬M.AP) (i j : ℤ)
    (hp : 1≤j.natAbs) (hl : j.natAbs≤3) (h : i= -2*j) (he : M.a^i*M.b^j=1) : False := by
  apply M.curve_avoid hr hn _ hp hl
  apply zabs (i:=j)
  rw [h,zpow_mul,zpow_neg,zpow_ofNat,inv_zpow,mul_comm,← div_eq_mul_inv,← div_zpow] at he
  exact he

theorem forbidden (hr : M.rev=false) (hn : ¬M.AP) (v : Site) (hv : banned v) :
    M.a^v.i*M.b^v.j ≠ 1 := by
  rcases v with ⟨i,j⟩
  dsimp [banned] at hv ⊢
  intro he
  rcases hv with h|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨hp,hl,rfl|h⟩|⟨hp,hl,h⟩
  · apply h
    simpa [Frame.d,M.uniform.mpr hr] using M.phase_dvd he
  · rw [zpow_zero,one_mul] at he
    exact (M.no_single_third hr).2 (h ▸ zabs he)
  · rw [zpow_zero,mul_one] at he
    exact (M.no_single_third hr).1 (h ▸ zabs he)
  · rw [zpow_neg,mul_comm,← div_eq_mul_inv,← div_zpow] at he
    rw [Int.natAbs_neg] at h
    have hw := zabs he
    rw [h,div_pow,div_eq_one] at hw
    exact M.no_third (by rw [div_pow,hw,div_self'])
  · rw [← mul_zpow] at he
    have hx := zabs he
    by_cases hd : i.natAbs=1
    · rw [hd,pow_one] at hx
      exact hn (.inl hx)
    exact M.bend_long hr hn (j:=i.natAbs) (by omega) hx
  · exact M.swap.no_curve hr (M.swap_not_ap hn) _ _ hp hl h ((mul_comm _ _).trans he)
  exact M.no_curve hr hn _ _ hp hl h he

end Hepta.Mirror.Hub

