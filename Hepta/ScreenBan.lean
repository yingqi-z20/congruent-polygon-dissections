module
public import Hepta.ScreenTurn

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Q42 Petal

theorem direct_phase (d : Circle) :
    M.directU d = ![M.u,M.u⁻¹*d,M.a,M.b,M.thirdU d] := by
  funext i
  fin_cases i <;> simp [directU,g,thirdU]
  rfl

theorem distinct_phase (hh : 9<M.h) {d : Circle} (hd : d^M.h=1)
    (ha : M.a^7 ≠ M.thirdU d ^ 7) (hb : M.b^7 ≠ M.thirdU d ^ 7) :
    Function.Injective (fun i => (M.directU d i:ℂ)^7) := by
  obtain ⟨hu,hr⟩ := M.outer_order hh hd
  obtain ⟨h₁,h₂⟩ := hr _ M.roots.1
  obtain ⟨h₃,h₄⟩ := hr _ M.roots.2.1
  obtain ⟨h₅,h₆⟩ := hr (M.thirdU d) (by unfold thirdU;split;exact hd;exact one_pow _)
  have h₇ := M.tilt_seventh.2.2
  intro i j h
  dsimp only at h
  rw [← Circle.coe_pow,← Circle.coe_pow,Circle.coe_inj,M.direct_phase] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind

theorem asymmetric (hh : 9<M.h) {d : Circle} (hd : d^M.h=1)
    (ha : M.a^7 ≠ M.thirdU d ^ 7) (hb : M.b^7 ≠ M.thirdU d ^ 7) :
    ∃ (p : ℂ) (w : Germ M.L p) (i : Fin 5), p^7=1 ∧
      M.q w (M.L.f i).symm 1 false=1 ∧ M.q w (M.L.f i).symm d true=0 := by
  by_contra! hn
  have h : Compass (root 42) := ⟨root_primitive (by decide),isolating⟩
  apply h.ban (L:=M.L) (T:=fun i => (M.g i).t) (M.screen_closed d)
    (fun _ hx _ hy => M.short h hx.1 hy.1) (fun _ => Circle.norm_coe _)
    (M.distinct_phase hh hd ha hb) (M.change_fit d)
  intro p hp w
  obtain ⟨i,hi⟩ := (w.coverage _).mp w.root
  have hw : M.q w (M.L.f i).symm 1 false=1 := (M.q_pos _ _).mpr hi
  refine ⟨i,M.cover_label w d i hw ?_⟩
  have := hn _ w i hp hw
  have := M.q_bound w (M.L.f i).symm d true
  omega

theorem off_axis (hh : 9<M.h) :
    ∃ (p : ℂ) (w : Germ M.L p) (i : Fin 5), p^7=1 ∧
      M.q w (M.L.f i).symm 1 false=1 ∧ M.q w (M.L.f i).symm 1 true=0 := by
  apply M.asymmetric hh (one_pow _)
  · simpa [thirdU] using M.tilt_seventh.1
  simpa [thirdU] using M.tilt_seventh.2.1

end Hepta.Mirror.Hub

