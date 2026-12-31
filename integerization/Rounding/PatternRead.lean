module

public import Rounding.PatternReadIso

@[expose] public section

/-! The final selected source set for each edge label is determined by finitely many affine tests. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {d B C L n : ℕ} {H : Type*} {D : Set ℂ} {P : Pattern Γ I S T} {z z' : ℂ}

variable [Finite S] [Finite T]

theorem piecewise_selected (P : Pattern Γ I S T)
    (hD : ∀ z ∈ D, ∀ a : Γ, z + (a:ℂ) ∈ D)
    (hlayer : ∀ u, Piecewise D (fun z => z ∈ P.layer u))
    (hlegal : ∀ i, Piecewise D (fun z => z ∈ P.legal i))
    (f : I → ℂ → ℝ) (col : S ⊕ T → ℂ → Fin C) (port : I → ℂ → Fin B)
    (axes : ℂ → H) (π₀ : H → (S ⊕ T) → (S ⊕ T) → Γ → Grid d)
    (hf : ∀ i, Piecewise D (f i)) (hc : ∀ u, Piecewise D (col u))
    (hp : ∀ i, Piecewise D (port i)) (ha : Piecewise D axes)
    (A : ∀ z, z ∈ D → Atlas (P.graph z) d B)
    (hρ : ∀ z hz x y k, (A z hz).ρ x y ≤ k ↔ (P.graph z).Link x y k)
    (hπ : ∀ z hz c x, (A z hz).π c x =
      π₀ (axes (z + (c.val.2:ℂ))) c.val.1 x.val.1 (x.val.2 - c.val.2))
    (hproper : ∀ z hz, (A z hz).Proper (P.labels z col port) L)
    (p : ℕ → Size) (hL : B ≤ L)
    (hfit : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (selected : I → ℂ → Prop)
    (hsel : ∀ z hz i, selected i z ↔ ∃ e : P.E z, e.val = (i,0) ∧
      (A z hz).roundFlow (P.labels z col port) L p (P.flow z f) e = 1) :
    ∀ i, Piecewise D (selected i) := by
  let n := View.radius B C L (Cover.J B d) + L + Cover.conflict B L
  obtain ⟨s,hs⟩ := P.read_tests hD hlayer hlegal f col port axes hf hc hp ha n
  intro i
  have forward (u v : ℂ) (hu : u ∈ D) (hv : v ∈ D)
      (h : P.Reads f col port axes n u v) (hselu : selected i u) : selected i v := by
    obtain ⟨e,he,hout⟩ := (hsel u hu i).mp hselu
    have h₀ : e.val.2 = 0 := congrArg Prod.snd he
    have hm : e.val.2 ∈ P.steps n := by rw [h₀]; exact P.zero_mem_steps n
    let e' : P.E v := ⟨e.val,(h.agree.legal _ hm _).mp e.property⟩
    refine (hsel v hv i).mpr ⟨e',he,?_⟩
    have heq := h.run_eq π₀ (A u hu) (A v hv) (hρ u hu) (hρ v hv)
      (hπ u hu) (hπ v hv) (hproper u hu) (hproper v hv) p hL hfit (e := e) (e' := e') rfl h₀
    exact heq.symm.trans hout
  refine ⟨s,?_⟩
  intro u hu v hv he
  have h := hs u hu v hv he
  exact propext ⟨forward u v hu hv h,forward v u hv hu h.symm⟩

end Rounding.Pattern
