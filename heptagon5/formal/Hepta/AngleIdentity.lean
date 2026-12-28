module
public import Hepta.AxialScalar

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {F} {s : ℕ} {A C z : ℂ} {v : State}

theorem Law.identity (h : F.Law s z v) (ha : F.D.agrees s) (hh : 6 < F.h)
    (hc : F.Common C A) (hn : C≠conj C) (hz : z≠0) (hv : v≠0) :
    let a := F.component s false
    Pencil.balance (F.component (s-1)) (F.component (s+1)) a C A z (Pencil.direction a z)=0 := by
  dsimp only
  have hs : 1≤s := le_trans (by decide) (F.away hh ha)
  have hm := h.rear ha hs hc
  have hp := h.front ha hc
  have hl := h.link ha hs hc hn hz
  have hx := hm.response
  have hy := hp.response
  rw [hl] at hx
  by_cases hu : v.1=0
  · obtain ⟨e₀,e₁⟩ := F.slopes hh ha
    rw [← F.field_slope] at e₀ e₁
    have hw : conj (sliceDiff (F.component (s+1)))*offsetDuo A v.1 v.2.2 true ≠ 0 := by
      intro e
      exact hv (Prod.ext hu (Prod.ext (offset_zero _ hm hu e₀ (hl.trans e)) (offset_zero _ hp hu e₁ e)))
    have he : channel (F.component (s-1)) z=0 := by
      apply (mul_eq_zero.mp _).resolve_right hw
      rw [← hx,hu]
      simp [force]
    have hf : channel (F.component (s+1)) z=0 := by
      apply (mul_eq_zero.mp _).resolve_right hw
      rw [← hy,hu]
      simp [force]
    simp [Pencil.balance,he,hf]
  apply Pencil.scalar (h.primary ha) hu
  rw [Pencil.balance]
  linear_combination channel (F.component (s+1)) z * hx - channel (F.component (s-1)) z * hy

theorem Full.identity (hf : F.Full s) (ha : F.D.agrees s) (hh : 6 < F.h)
    (hc : F.Common C A) (hn : C≠conj C) (z) (hz : z≠0) :
    let a := F.component s false
    Pencil.balance (F.component (s-1)) (F.component (s+1)) a C A z (Pencil.direction a z)=0 := by
  obtain ⟨v,hv,h⟩ := hf z
  exact h.identity ha hh hc hn hz hv

end Hepta.Mirror.Frame

