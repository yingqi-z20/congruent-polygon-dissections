module

public import Rounding.Lattice
public import Rounding.Matching

@[expose] public section
/-! A finite list of layer and edge types. A component at base z uses
the actual offsets in Γ. Parallel shifts with distinct labels stay distinct. -/
noncomputable section
namespace Rounding
open scoped Classical

structure Pattern (Γ : AddSubgroup ℂ) (I S T : Type) where
  src : I → S
  dst : I → T
  v : I → Γ
  source : S → Set ℂ
  target : T → Set ℂ
  legal : I → Set ℂ
  ends : ∀ i x, x ∈ legal i → x ∈ source (src i) ∧ x + (v i : ℂ) ∈ target (dst i)

namespace Pattern
variable {Γ : AddSubgroup ℂ} {I S T : Type} (P : Pattern Γ I S T) (z : ℂ)

def layer : S ⊕ T → Set ℂ := Sum.elim P.source P.target

abbrev V := { p : (S ⊕ T) × Γ // z + (p.2 : ℂ) ∈ P.layer p.1 }
abbrev E := { p : I × Γ // z + (p.2 : ℂ) ∈ P.legal p.1 }

def graph : Graph (P.V z) (P.E z) where
  src e := ⟨(.inl (P.src e.val.1),e.val.2),(P.ends _ _ e.property).1⟩
  dst e := ⟨(.inr (P.dst e.val.1),e.val.2 + P.v e.val.1),by
    change z + ((e.val.2 + P.v e.val.1 : Γ) : ℂ) ∈ P.target _
    rw [AddSubgroup.coe_add,← add_assoc]
    exact (P.ends _ _ e.property).2⟩

def side (x : P.V z) : Bool := x.val.1.isLeft

theorem bipartite : (P.graph z).Bipartite (P.side z) := fun _ => ⟨rfl,rfl⟩

def flow (f : I → ℂ → ℝ) (e : P.E z) : ℝ := f e.val.1 (z + (e.val.2 : ℂ))

end Pattern
end Rounding
