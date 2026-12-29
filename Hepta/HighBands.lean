module
public import Hepta.HighSample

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

def echo (j : ℕ) := ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), M.band w g j false ≠ 0

theorem flip_band (j : ℕ) : M.band w g j true =
    conj (M.band w (g.trans (mirror true)) j false) := by
  have he (x : Circle) : sample (g.trans (mirror true)) x⁻¹ false = sample g x true := by
    ext z : 1
    simp only [sample_apply,swapConj_false,swapConj_true,Circle.coe_inv,map_mul,
      inv_eq_conj (Circle.norm_coe _)]
    rfl
  simp only [band,Cycle.fourier,LinearMap.coe_mk,AddHom.coe_mk,map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.inv (Cycle M.F.m))]
  refine sum_congr rfl fun x _ => ?_
  simp [q,Equiv.inv_apply,he,inv_eq_conj (Circle.norm_coe _)]

theorem mute (hn : ¬ M.echo j) : ∀ v ∈ M.charts, pick j v=0 := by
  apply M.no_band
  intro p w g b
  have hh (g : Iso) : M.band w g j false=0 := by_contra fun he => hn ⟨p,w,g,he⟩
  cases b
  · exact hh _
  rw [M.flip_band,hh,map_zero]

/-- In one triangular residue class each adjacent residue on either side
must occur in a real, unreflected occupancy pattern. -/
theorem adjacent :
    ∃ s, M.F.D.agrees s ∧ ∀ b : Bool, ∃ j, M.F.D.agrees j ∧ j%M.h=s%M.h ∧
      M.echo (neighbor j b) := by
  obtain ⟨j,k,hj,hk,hh,hp⟩ := M.pair_signals M.chart_mem
  refine ⟨j,hj.triangle,fun b => ?_⟩
  by_contra! hn
  have he := M.lock_signal hj (b:=b) (M.mute (hn j hj.triangle rfl))
  have hf := M.lock_signal hk (b:=b) (M.mute (hn k hk.triangle hh.symm))
  exact hp (congrArg (· ^ 2) (M.lock_unique he hf))

end Hepta.Mirror.Hub

