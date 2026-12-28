module
public import Hepta.HighActive

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

variable {u w y : ℕ → Duo} {T : Submodule ℂ (Profile M.F.m)}

theorem twice_unique {i l : Fin M.F.m} (hi : i.val ≤ l.val)
    (hh : i.val % M.h = l.val % M.h)
    (he : M.power i.val ^ 2 = M.power l.val ^ 2)
    (hs : 2*i.val < M.F.m ↔ 2*l.val < M.F.m) : i=l := by
  have hm : M.F.m ∣ (l.val-i.val)*2 := by
    apply M.period.mpr
    refine ⟨dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' hi).mp hh) _,?_⟩
    have ht : M.u^(i.val*2)=M.u^(l.val*2) := by
      apply Circle.ext
      rw [Circle.coe_pow,Circle.coe_pow,pow_mul,pow_mul]
      exact he
    rw [← mul_left_cancel_iff (a := M.u^(i.val*2)),mul_one,← pow_add,← Nat.add_mul,
      Nat.add_sub_of_le hi,ht]
  apply Fin.ext
  by_contra hn
  have := Nat.le_of_dvd (show 0 < (l.val-i.val)*2 by omega) hm
  omega

theorem pair_signals (ht : M.D.contains M.L T) :
    ∃ j k, M.Signal T j ∧ M.Signal T k ∧ j % M.h = k % M.h ∧
      M.power j ^ 2 ≠ M.power k ^ 2 := by
  classical
  by_contra! hn
  let I := M.signals T
  let f (i : ↥I) : Bool × Bool :=
    (decide (i.val.val % M.h=M.F.r),decide (2*i.val.val < M.F.m))
  have hi : Function.Injective f := by
    intro i l he
    have hi := M.mem_signals.mp i.property
    have hl := M.mem_signals.mp l.property
    simp only [f,Prod.mk.injEq,decide_eq_decide] at he
    have hh : i.val.val%M.h=l.val.val%M.h := by
      have hx := M.F.agree_grid.mp hi.triangle
      have hy := M.F.agree_grid.mp hl.triangle
      unfold h at he ⊢
      omega
    have hp := hn _ _ hi hl hh
    apply Subtype.ext
    rcases le_total i.val.val l.val.val with hw|hw
    · exact M.twice_unique hw hh hp he.2
    exact (M.twice_unique hw hh.symm hp.symm he.2.symm).symm
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool] at hh
  have he : 12 ≤ I.card := M.signal_count ht
  omega

end Hepta.Mirror.Hub

