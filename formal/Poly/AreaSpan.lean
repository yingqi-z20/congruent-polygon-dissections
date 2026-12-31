module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Poly.AreaClip
public import Mathlib.Analysis.Convex.Caratheodory

@[expose] public section

/-! Every finite polygonal union is an integer sum of nondegenerate
triangles almost everywhere. Carathéodory gives a finite union, and
clipping by three half-planes resolves arbitrary overlaps. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex MeasureTheory Filter TriGrid Boards

variable {a b c z : ℂ} {P Q : Set ℂ} {f g : ℂ → ℤ}

theorem thin_zero (hc : Convex ℝ P) (ht : ¬ (interior P).Nonempty) :
    mark P =ᵐ[volume] 0 := by
  have he := Set.not_nonempty_iff_eq_empty.mp ht
  apply ae_iff.mpr
  apply measure_mono_null _ (hc.addHaar_frontier volume)
  intro z hz
  exact ⟨subset_closure (by_contra fun h => hz (mark_no h)),by rw [he]; simp⟩

theorem tri_sides (ht : (interior (tri a b c)).Nonempty) :
    ∃ L K H : Wall, tri a b c = side L ∩ side K ∩ side H := by
  obtain ⟨e,ha,hb,hc⟩ := coordinates ht
  let L : Wall := (LinearMap.fst ℝ ℝ ℝ).toAffineMap.comp e.symm.toAffineMap
  let K : Wall := (LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp e.symm.toAffineMap
  let H : Wall := AffineMap.const ℝ ℂ 1 - L - K
  refine ⟨L,K,H,?_⟩
  rw [← image_base ha hb hc]
  ext z
  have he : z ∈ e '' base ↔ e.symm z ∈ base := by
    constructor
    · rintro ⟨p,hp,rfl⟩
      rwa [e.symm_apply_apply]
    · intro hz
      exact ⟨_,hz,e.apply_symm_apply z⟩
  rw [he]
  change 0 ≤ L z ∧ 0 ≤ K z ∧ L z + K z ≤ 1 ↔ (0 ≤ L z ∧ 0 ≤ K z) ∧ 0 ≤ 1-L z-K z
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩,by linarith⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,h₂,by linarith⟩

theorem Span.triangle_mul (hf : Span f) (a b c : ℂ) : Span (f * mark (tri a b c)) := by
  by_cases h : (interior (tri a b c)).Nonempty
  · obtain ⟨L,K,H,he⟩ := tri_sides h
    rw [he,mark_inter,mark_inter,← mul_assoc,← mul_assoc]
    exact ((hf.side_mul L).side_mul K).side_mul H
  · have he := thin_zero (convex_convexHull ℝ _) h
    apply Span.zero.congr
    filter_upwards [he] with z hz
    rw [Pi.mul_apply,hz,Pi.zero_apply,mul_zero]

theorem Span.mul (hf : Span f) (hg : Span g) : Span (f*g) := by
  induction hg with
  | zero => rw [mul_zero]; exact .zero
  | triangle a b c => exact hf.triangle_mul a b c
  | sub _ _ h₁ h₂ => rw [mul_sub]; exact h₁.sub h₂
  | congr _ he ih => exact ih.congr (EventuallyEq.rfl.mul he)

theorem Span.union (hp : Span (mark P)) (hq : Span (mark Q)) :
    Span (mark (P ∪ Q)) := by
  have he : mark (P ∪ Q) = mark P + mark Q - mark P * mark Q := by
    funext z
    rw [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    by_cases h : z ∈ P <;> by_cases k : z ∈ Q <;>
      simp [mark,bit,mem_union,h,k]
  rw [he]
  exact (hp.add hq).sub (hp.mul hq)

theorem Span.biUnion {ι : Type*} {S : Set ι} (h : S.Finite) (A : ι → Set ℂ)
    (ha : ∀ i ∈ S, Span (mark (A i))) : Span (mark (⋃ i ∈ S, A i)) := by
  induction S, h using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty,show mark ∅ = 0 by funext z; exact mark_no (by simp)]
    exact .zero
  | @insert a S _ _ ih =>
    rw [biUnion_insert]
    exact (ha a (mem_insert ..)).union (ih fun i hi => ha i (mem_insert_of_mem _ hi))

private theorem three_points {S : Finset ℂ} (hne : S.Nonempty)
    (ha : AffineIndependent ℝ ((↑) : S → ℂ)) :
    ∃ a b c : ℂ, (S : Set ℂ) = {a,b,c} := by
  classical
  let : Nonempty S := ⟨⟨_,hne.choose_spec⟩⟩
  have hle : S.card ≤ 3 := by
    rw [← Fintype.card_coe,← ha.finrank_vectorSpan_add_one]
    have h := (vectorSpan ℝ (range ((↑) : S → ℂ))).finrank_le
    rw [Module.finrank_eq_card_basis basisOneI,Fintype.card_fin] at h
    omega
  have hpos := Finset.card_pos.mpr hne
  rcases show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega with h|h|h
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨a,a,a,by simp⟩
  · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨a,b,b,by simp⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp h
    exact ⟨a,b,c,by simp⟩

theorem hull_triangles (V : Set ℂ) :
    convexHull ℝ V = ⋃ a ∈ V, ⋃ b ∈ V, ⋃ c ∈ V, tri a b c := by
  ext z
  constructor
  · rw [convexHull_eq_union]
    intro hz
    obtain ⟨S,hS,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨ha,hz⟩ := mem_iUnion.mp hz
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hz
      simp at hz
    obtain ⟨a,b,c,he⟩ := three_points hne ha
    rw [he] at hS hz
    exact mem_iUnion₂.mpr ⟨a,hS (by simp),mem_iUnion₂.mpr ⟨b,hS (by simp),
      mem_iUnion₂.mpr ⟨c,hS (by simp),hz⟩⟩⟩
  · intro hz
    obtain ⟨a,ha,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨b,hb,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp hz
    exact convexHull_mono (by rintro x (rfl|rfl|rfl) <;> assumption : ({a,b,c}:Set ℂ) ⊆ V) hz

theorem span_region (hp : Region P) : Span (mark P) := by
  obtain ⟨K,hK,hc,rfl⟩ := hp
  rw [sUnion_eq_biUnion]
  apply Span.biUnion hK
  intro C hC
  obtain ⟨V,hV,rfl⟩ := (hc C hC).finite
  rw [hull_triangles]
  exact Span.biUnion hV _ fun a _ => Span.biUnion hV _ fun b _ =>
    Span.biUnion hV _ fun c _ => .triangle a b c

end Poly.Area
