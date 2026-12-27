module
public import Hepta.Specialize
public import Hepta.Normalize
public import Hepta.Cyclotomic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section
noncomputable section
namespace Hepta.Mirror
open Function Module Complex
open scoped ComplexConjugate

variable {L : Layout 7} {q : Fin 3 → Placement} {m : ℕ}

def six (q : Fin 3 → Placement) (j : Bool × Fin 3) : ℂ :=
  swapConj j.1 (q j.2).alignedT

theorem raw_mem (q : Fin 3 → Placement) (b : Bool) (i : Fin 3) :
    swapConj b (q i).t ∈ Set.range (six q) := by
  refine ⟨(xor b (q i).rev,i),?_⟩
  cases b <;> cases h : (q i).rev <;> simp [six,Placement.alignedT,h]

theorem displacements_le (hm : 0 < m) (q : Fin 3 → Placement) :
    Submodule.span ℚ (displacementSet (pack q) m 0 0) ≤
      (Submodule.span (Cyc m) (Set.range (six q))).restrictScalars ℚ := by
  rw [Submodule.span_le]
  rintro _ ⟨i,⟨b,y⟩,hy,rfl⟩
  let V := Submodule.span (Cyc m) (Set.range (six q))
  change vect (b,y) ((pack q i).atPt 0 - 0) ∈ V
  have h (a : Placement) : vect (b,y) (a.atPt 0 - 0) = (y : ℂ) * swapConj b a.t := by
    simp [vect,Placement.atPt,swapConj]
  rw [h]
  let c : Cyc m := ⟨y,mem_cyc hm hy⟩
  have he (z : ℂ) : (y : ℂ) * z = c • z := rfl
  rw [he]
  apply V.smul_mem
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [one,swapConj]
  · simp [flip,swapConj]
  · rw [pack_more]
    exact Submodule.subset_span (raw_mem q b k)

theorem six_independent (h : L.realizes (pack q)) (hm : 0 < m) (h7 : ¬7 ∣ m)
    (hu : ∀ i, (q i).u ^ m = 1) :
    LinearIndependent (Cyc m) (six q) := by
  have hu' (i) : (pack q i).u ^ m = 1 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact one_pow _
    · exact one_pow _
    · rw [pack_more, hu]
  let V := Submodule.span (Cyc m) (Set.range (six q))
  have he (j) : root 7 ^ j ∈ V :=
    displacements_le hm q (Layout.vertices_in_span h hu' (c := 0) (d := 0) (.inl rfl) j)
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  have : FiniteDimensional (Cyc m) V := Module.Finite.span_of_finite _ (Set.finite_range _)
  exact six_subspace hm h7 V he

theorem separate (hm : 0 < m) (h : LinearIndependent (Cyc m) (six q))
    (x : Circle) : ∃ p, Separates q p m x := by
  let V := Submodule.span (Cyc m) (six q '' {(false,0)}ᶜ)
  have h0 : V.mkQ (six q (false,0)) ≠ 0 := fun e =>
    h.notMem_span (false,0) ((Submodule.Quotient.mk_eq_zero V).mp e)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (Cyc m) h0
  let F : ℂ →ₗ[Cyc m] Cyc m := f.comp V.mkQ
  have he (j : Bool × Fin 3) : F (six q j) ≠ 0 ↔ j = (false,0) := by
    constructor
    · intro hn
      by_contra h'
      have hz : V.mkQ (six q j) = 0 :=
        (Submodule.Quotient.mk_eq_zero V).mpr (Submodule.subset_span ⟨j,h',rfl⟩)
      exact hn (by simp [F,hz])
    · rintro rfl
      exact hf
  let p := (algebraMap (Cyc m) ℂ).toAddMonoidHom.comp
    (F.toAddMonoidHom.comp (AddMonoidHom.mulLeft (x:ℂ)⁻¹))
  refine ⟨p,?_⟩
  intro b i y hy
  have hxy : ((x:ℂ)⁻¹ * y) ^ m = 1 := by
    rw [mul_pow,inv_pow,← Circle.coe_pow,← Circle.coe_pow,hy,inv_mul_cancel₀]
    exact Circle.coe_ne_zero _
  let a : Cyc m := ⟨(x:ℂ)⁻¹*y,mem_cyc hm hxy⟩
  have ha : a ≠ 0 := fun e => mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero x))
    (Circle.coe_ne_zero y) (congrArg Subtype.val e)
  have hp (z : ℂ) : p ((y:ℂ)*z) = algebraMap (Cyc m) ℂ (a * F z) := by
    change algebraMap (Cyc m) ℂ (F ((x:ℂ)⁻¹ * (y*z))) = _
    rw [← mul_assoc, show (x:ℂ)⁻¹ * y * z = a • z from rfl,map_smul,smul_eq_mul]
  change p ((y:ℂ) * six q (b,i)) ≠ 0 ↔ _
  rw [hp,ne_eq,map_eq_zero_iff _ (algebraMap (Cyc m) ℂ).injective,← ne_eq,
    mul_ne_zero_iff,he]
  simp [ha]

/-- The heptagon cannot tile by a conjugate pair and three more pieces
unless their actual rotations generate the seventh roots of unity. -/
theorem seven_dvd (h : L.realizes (pack q)) (hm : 0 < m)
    (hu : ∀ i, (q i).u ^ m = 1) : 7 ∣ m := by
  by_contra h7
  exact not_separated h hm h7 hu (separate hm (six_independent h hm h7 hu))

end Hepta.Mirror

namespace Hepta.Layout

/-- Theorem 11. This formulation does not assume the existence of a finite
exponent. Every possible common exponent is divisible by seven. -/
theorem Period.seven_dvd {L : Layout 7} {m : ℕ} (h : L.Period m) : 7 ∣ m := by
  by_cases h0 : m = 0
  · simp [h0]
  rcases L.partner (by decide) with hr|hr
  · exact h.rotation hr
  obtain ⟨L',hp,h₀,h₁⟩ := normalize_pair hr
  obtain ⟨q,hq,_,hu⟩ := normalized_pack h₀ h₁
  exact Mirror.seven_dvd hq (Nat.pos_of_ne_zero h0) (hu m ((hp m).mp h))

end Hepta.Layout
