module

public import Rounding.PatternPath
public import Rounding.PatternLabels
public import Rounding.WallBasic

@[expose] public section

/-! Collect all affine tests needed on a finite set of potential offsets. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {d B C L n : ℕ} {H : Type*} {D : Set ℂ} {P : Pattern Γ I S T} {z z' : ℂ}

/-- In addition to graph data, record the initial flow and all local labels. -/
structure Reads (P : Pattern Γ I S T) (f : I → ℂ → ℝ) (col : S ⊕ T → ℂ → Fin C)
    (port : I → ℂ → Fin B) (axes : ℂ → H) (n : ℕ) (z z' : ℂ) : Prop where
  agree : P.Agree z z' n
  weight : ∀ a ∈ P.steps n, ∀ i, f i (z+(a:ℂ)) = f i (z'+(a:ℂ))
  colour : ∀ a ∈ P.steps n, ∀ u, col u (z+(a:ℂ)) = col u (z'+(a:ℂ))
  number : ∀ a ∈ P.steps n, ∀ i, port i (z+(a:ℂ)) = port i (z'+(a:ℂ))
  axis : ∀ a ∈ P.steps n, axes (z+(a:ℂ)) = axes (z'+(a:ℂ))

theorem Reads.symm {f : I → ℂ → ℝ} {col : S ⊕ T → ℂ → Fin C}
    {port : I → ℂ → Fin B} {axes : ℂ → H}
    (h : P.Reads f col port axes n z z') : P.Reads f col port axes n z' z :=
  ⟨h.agree.symm,fun a ha i => (h.weight a ha i).symm,fun a ha u => (h.colour a ha u).symm,
    fun a ha i => (h.number a ha i).symm,fun a ha => (h.axis a ha).symm⟩

private theorem family {J : Type} [Finite J] {X : Type*}
    {g : J → ℂ → X} (h : ∀ j, Piecewise D (g j)) :
    Piecewise D (fun z j => g j z) := by
  let _ := Fintype.ofFinite J
  choose s hs using h
  refine ⟨Finset.univ.biUnion s,?_⟩
  intro x hx y hy he
  funext j
  exact hs j x hx y hy (fun l hl => he l (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hl⟩))

private theorem translated {X : Type*} {g : ℂ → X} (h : Piecewise D g)
    (hD : ∀ z ∈ D, ∀ a : Γ, z + (a:ℂ) ∈ D) (a : Γ) :
    Piecewise D (fun z => g (z+(a:ℂ))) := by
  let t : ℂ →ᵃ[ℝ] ℂ :=
    { toFun := fun z => z+(a:ℂ)
      linear := LinearMap.id
      map_vadd' := by
        intro y x
        change x + y + (a:ℂ) = x + (y + (a:ℂ))
        rw [add_assoc] }
  exact h.comp_affine t (fun z hz => hD z hz a)

theorem read_tests [Finite S] [Finite T] (P : Pattern Γ I S T)
    (hD : ∀ z ∈ D, ∀ a : Γ, z + (a:ℂ) ∈ D)
    (hlayer : ∀ u, Piecewise D (fun z => z ∈ P.layer u))
    (hlegal : ∀ i, Piecewise D (fun z => z ∈ P.legal i))
    (f : I → ℂ → ℝ) (col : S ⊕ T → ℂ → Fin C) (port : I → ℂ → Fin B)
    (axes : ℂ → H) (hf : ∀ i, Piecewise D (f i)) (hc : ∀ u, Piecewise D (col u))
    (hp : ∀ i, Piecewise D (port i)) (ha : Piecewise D axes) (n : ℕ) :
    ∃ s : Finset (ℂ →ᵃ[ℝ] ℝ), ∀ z ∈ D, ∀ z' ∈ D,
      (∀ l ∈ s, 0 < l z ↔ 0 < l z') → P.Reads f col port axes n z z' := by
  have hr := (family hlayer).map₂ ((family hlegal).map₂
    ((family hf).map₂ ((family hc).map₂ ((family hp).map₂ ha Prod.mk) Prod.mk) Prod.mk)
      Prod.mk) Prod.mk
  obtain ⟨s,hs⟩ := family (fun a : P.steps n => translated hr hD a.val)
  refine ⟨s,?_⟩
  intro z hz z' hz' he
  have eq := hs z hz z' hz' he
  simp only [funext_iff,Prod.mk.injEq] at eq
  exact ⟨⟨fun a ha u => iff_of_eq ((eq ⟨a,ha⟩).1 u),
      fun a ha i => iff_of_eq ((eq ⟨a,ha⟩).2.1 i)⟩,
    fun a ha => (eq ⟨a,ha⟩).2.2.1,fun a ha => (eq ⟨a,ha⟩).2.2.2.1,
    fun a ha => (eq ⟨a,ha⟩).2.2.2.2.1,fun a ha => (eq ⟨a,ha⟩).2.2.2.2.2⟩

end Rounding.Pattern
