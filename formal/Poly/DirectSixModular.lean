module

public import Poly.DirectSixRank

@[expose] public section

/-! The finite-field reduction in §5 of the original proof. The final
rank arguments use power series instead of enumerating these vectors. -/

noncomputable section
namespace Poly.DirectSix

local instance : Fact (Nat.Prime 367) := ⟨by decide +kernel⟩

/-- Use the prime 61 and then the 61st root 47 modulo 367 from the
original calculation, with no algebraicity assumption on translations.
In order 30 the geometric partner excludes the published survivor. -/
theorem modular_rank {η : ℂ} {m : ℕ} (D : Dissection 5 6) (hm : m=30 ∨ m=60)
    (hη : IsPrimitiveRoot η m) (b : Fin 6 → ℕ) (t : Fin 6 → ℂ)
    (hb : ∀ i, b i < m) (he : ∀ i, b i % 30 = exponents i)
    (hf : ∀ i z, D.f i z = η ^ b i * z + t i) :
    let ρ : ZMod 61 := if m=30 then 4 else 2
    ∃ w : Fin 6 → ZMod 61, Normalized w ∧ w 4 = 0 ∧ w 5 = 0 ∧
      (m=30 → w ≠ survivor) ∧ (finiteMatrix m ρ b w).rank ≤ directRank m η b t := by
  intro ρ
  let : Fact (Nat.Prime 61) := ⟨by decide⟩
  let : NeZero ((m:ℕ):ZMod 61) := ⟨by rcases hm with rfl|rfl <;> decide⟩
  have hρ : IsPrimitiveRoot ρ m := by
    rcases hm with rfl|rfl
    · exact rho30
    · exact rho60
  have hne : η^(b 4) ≠ η^(b 5) := by
    intro h
    have hh := hη.pow_inj (hb 4) (hb 5) h
    have hx := he 4
    rw [hh,he] at hx
    exact (by decide : exponents 5 ≠ exponents 4) hx
  obtain ⟨a,c,h₄,h₅,f,hcomp,hn⟩ := specialize D (by decide) (by decide) (by omega)
    hη hρ b t hf 4 5 hne
  let τ := residual (fun i => η ^ b i) t a c
  have hz (i) (h : τ i = 0) : f (entry η τ i) = 0 := by
    rw [show entry η τ i = 0 from Subtype.ext h,map_zero]
  refine ⟨fun i => f (entry η τ i),hn,hz 4 h₄,hz 5 h₅,?_,?_⟩
  · rintro rfl
    have h : b = exponents := funext fun i => (Nat.mod_eq_of_lt (hb i)).symm.trans (he i)
    subst b
    exact no_survivor D hη t hf a c f hcomp
  · exact (rank_le m b hcomp).trans_eq (residual_rank hη.pow_eq_one b t a c)

end Poly.DirectSix
