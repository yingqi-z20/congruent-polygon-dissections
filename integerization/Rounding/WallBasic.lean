module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Set.Finite.Powerset

/-! Functions specified by finitely many affine comparisons. Values on
the boundary of an open half-plane are handled by the false branch. -/

@[expose] public section
noncomputable section
namespace Rounding
open Set
open scoped Classical
variable {α β γ : Type*} {D E : Set ℂ} {f : ℂ → α} {g : ℂ → β}

def Piecewise (D : Set ℂ) (f : ℂ → α) : Prop :=
  ∃ s : Finset (ℂ →ᵃ[ℝ] ℝ), ∀ x ∈ D, ∀ y ∈ D,
    (∀ l ∈ s, 0 < l x ↔ 0 < l y) → f x = f y

namespace Wall
variable (s : Finset (ℂ →ᵃ[ℝ] ℝ))

def pattern (x : ℂ) : Set s := {l | 0 < l.val x}

theorem pattern_eq (x y : ℂ) :
    pattern s x = pattern s y ↔ ∀ l ∈ s, 0 < l x ↔ 0 < l y := by
  constructor
  · intro e l hl
    exact Set.ext_iff.mp e ⟨l,hl⟩
  · intro e
    exact Set.ext (fun l => e l.val l.property)

/-- Realized patterns use the value at any witness in D. An unrealized
pattern is filled with a specified default. -/
def table (D : Set ℂ) (f : ℂ → α) (a : α) (p : Set s) : α :=
  if h : ∃ x ∈ D, pattern s x = p then f h.choose else a

theorem table_eq (a : α)
    (h : ∀ x ∈ D, ∀ y ∈ D, (∀ l ∈ s, 0 < l x ↔ 0 < l y) → f x = f y) :
    EqOn (table s D f a ∘ pattern s) f D := by
  intro x hx
  have e : ∃ y ∈ D, pattern s y = pattern s x := ⟨x,hx,rfl⟩
  rw [Function.comp_apply,table,dite_eq_left e]
  exact h _ e.choose_spec.1 _ hx ((pattern_eq s _ _).mp e.choose_spec.2)

theorem from_pattern (F : Set s → α) : Piecewise univ (F ∘ pattern s) := by
  exact ⟨s,fun x _ y _ h => congrArg F ((pattern_eq s x y).mpr h)⟩

end Wall

namespace Piecewise

theorem finite_image (h : Piecewise D f) : (f '' D).Finite := by
  obtain ⟨s,hs⟩ := h
  apply (finite_range (Wall.table s D f (f 0))).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨Wall.pattern s x,Wall.table_eq s (f 0) hs hx⟩

theorem finite_range (h : Piecewise univ f) : (range f).Finite := by
  simpa only [image_univ] using h.finite_image

theorem bound {f : ℂ → ℝ} (h : Piecewise univ f) : ∃ K : ℝ, ∀ x, |f x| ≤ K := by
  obtain ⟨K,hK⟩ := h.finite_range.isBounded.exists_norm_le
  exact ⟨K,fun x => by simpa only [Real.norm_eq_abs] using hK _ (mem_range_self x)⟩

theorem mono (h : Piecewise D f) (he : E ⊆ D) : Piecewise E f := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun x hx y hy => hs x (he hx) y (he hy)⟩

theorem map (h : Piecewise D f) (F : α → β) : Piecewise D (fun x => F (f x)) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun x hx y hy e => congrArg F (hs x hx y hy e)⟩

theorem map₂ (hf : Piecewise D f) (hg : Piecewise D g) (F : α → β → γ) :
    Piecewise D (fun x => F (f x) (g x)) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨s ∪ t,?_⟩
  intro x hx y hy e
  change F (f x) (g x) = F (f y) (g y)
  rw [hs x hx y hy (fun l hl => e l (Finset.mem_union_left _ hl)),
    ht x hx y hy (fun l hl => e l (Finset.mem_union_right _ hl))]

theorem sub [Sub α] {g : ℂ → α} (hf : Piecewise D f) (hg : Piecewise D g) :
    Piecewise D (f - g) := hf.map₂ hg (· - ·)

theorem comp_affine (h : Piecewise D f) (g : ℂ →ᵃ[ℝ] ℂ) (he : MapsTo g E D) :
    Piecewise E (f ∘ g) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s.image (fun l => l.comp g),fun x hx y hy e =>
    hs _ (he hx) _ (he hy) (fun l hl => e _ (Finset.mem_image_of_mem _ hl))⟩

end Piecewise
end Rounding
