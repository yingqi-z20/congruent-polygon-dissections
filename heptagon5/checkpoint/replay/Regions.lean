/- Supplemental review of the geometric statement. No use of the impossibility
theorem. Only the project's original definitions and Mathlib are imported.
From formal/ after building Hepta.Basic:
  lake env lean ../checkpoint/replay/Regions.lean
-/
import Hepta.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Set.Card

open Set
namespace Hepta.Review

/-- A nonempty finite union of hulls of finite point sets, all with
nonempty interior. Neither repeated vertices nor ordering matter. -/
def Piece (X : Set Plane) : Prop :=
  ∃ U : Set (Set Plane), U.Finite ∧ U.Nonempty ∧
    (∀ s ∈ U, s.Finite ∧ (interior (convexHull ℝ s)).Nonempty) ∧
    ∀ z, z ∈ X ↔ ∃ s ∈ U, z ∈ convexHull ℝ s

/-- An unordered family of exactly five different regions.
Congruence is between every pair, with no preferred prototype. -/
def FiveRegions (T : Set Plane) : Prop :=
  ∃ A : Set (Set Plane), A.ncard = 5 ∧
    (∀ X ∈ A, Piece X) ∧
    (∀ X ∈ A, ∀ Y ∈ A, ∃ f : Plane ≃ᵢ Plane, f '' X = Y) ∧
    ⋃₀ A = T ∧
    ∀ X ∈ A, ∀ Y ∈ A, ∀ z, z ∈ interior X → z ∈ interior Y → X = Y

theorem piece_iff (X : Set Plane) : Piece X ↔ Polygonal X := by
  classical
  constructor
  · rintro ⟨U,hu,hn,hs,hx⟩
    -- Repeating a point leaves the hull unchanged. The genuine thickness
    -- condition is kept separately and cannot be created by this padding.
    have rep : ∀ s : Set Plane, ∃ v : List Plane,
        s ∈ U → 3 ≤ v.length ∧ {p | p ∈ v} = s := by
      intro s
      by_cases h : s ∈ U
      · obtain ⟨hf,hi⟩ := hs s h
        have hne : s.Nonempty := by
          by_contra h0
          rw [Set.not_nonempty_iff_eq_empty.mp h0,convexHull_empty,interior_empty] at hi
          exact not_nonempty_empty hi
        obtain ⟨p,hp⟩ := hne
        refine ⟨p :: p :: p :: hf.toFinset.toList,fun _ => ⟨by simp,?_⟩⟩
        ext z
        simp only [Set.mem_ofPred_eq,List.mem_cons,Finset.mem_toList,hf.mem_toFinset]
        constructor
        · rintro (rfl|rfl|rfl|hz)
          · exact hp
          · exact hp
          · exact hp
          · exact hz
        · exact fun hz => .inr (.inr (.inr hz))
      exact ⟨[],fun h' => (h h').elim⟩
    obtain ⟨v,hv⟩ := Classical.axiomOfChoice rep
    have incl (s) (h : s ∈ U) : v s ∈ hu.toFinset.toList.map v :=
      List.mem_map.mpr ⟨s,Finset.mem_toList.mpr (hu.mem_toFinset.mpr h),rfl⟩
    have orig (l) (h : l ∈ hu.toFinset.toList.map v) : ∃ s ∈ U, v s = l := by
      obtain ⟨s,hsx,rfl⟩ := List.mem_map.mp h
      exact ⟨s,hu.mem_toFinset.mp (Finset.mem_toList.mp hsx),rfl⟩
    obtain ⟨t,ht⟩ := hn
    refine ⟨_,List.ne_nil_of_mem (incl t ht),?_,?_⟩
    · intro l hl
      obtain ⟨s,h,rfl⟩ := orig l hl
      rw [(hv s h).2]
      exact ⟨(hv s h).1,((hs s h).1.isCompact_convexHull ℝ).isClosed,(hs s h).2⟩
    · ext z
      rw [hx,Set.mem_iUnion₂]
      constructor
      · rintro ⟨s,h,hz⟩
        exact ⟨_,incl s h,by rwa [(hv s h).2]⟩
      · rintro ⟨l,hl,hz⟩
        obtain ⟨s,h,rfl⟩ := orig l hl
        exact ⟨s,h,by rwa [(hv s h).2] at hz⟩
  · rintro ⟨L,hn,hs,rfl⟩
    let points (v : List Plane) := {z | z ∈ v}
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil L hn
    refine ⟨_,(List.finite_toSet L).image points,⟨_,v,hv,rfl⟩,?_,?_⟩
    · rintro _ ⟨l,hl,rfl⟩
      exact ⟨List.finite_toSet l,(hs l hl).2.2⟩
    · intro z
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨l,hl,hz⟩
        exact ⟨_,⟨l,hl,rfl⟩,hz⟩
      · rintro ⟨_,⟨l,hl,rfl⟩,hz⟩
        exact ⟨l,hl,hz⟩

theorem Piece.thick {X : Set Plane} (h : Piece X) : (interior X).Nonempty := by
  obtain ⟨U,_,⟨s,hs⟩,h,hx⟩ := h
  have sub : convexHull ℝ s ⊆ X := fun z hz => (hx z).mpr ⟨s,hs,hz⟩
  exact (h s hs).2.mono (interior_mono sub)

theorem Piece.move {X : Set Plane} (h : Piece X) (f : Plane ≃ᵢ Plane) :
    Piece (f '' X) := by
  obtain ⟨U,hu,hn,hs,hx⟩ := h
  have hull (s : Set Plane) : f '' convexHull ℝ s = convexHull ℝ (f '' s) :=
    f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull s
  refine ⟨_,hu.image (Set.image f),hn.image _,?_,?_⟩
  · rintro _ ⟨s,h,rfl⟩
    refine ⟨(hs s h).1.image f,?_⟩
    rw [← hull]
    change (interior (f.toHomeomorph '' convexHull ℝ s)).Nonempty
    rw [← f.toHomeomorph.image_interior]
    exact (hs s h).2.image _
  · intro z
    constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨s,hs,hz⟩ := (hx x).mp h
      exact ⟨_,⟨s,hs,rfl⟩,by rw [← hull]; exact ⟨x,hz,rfl⟩⟩
    · rintro ⟨_,⟨s,hs,rfl⟩,hz⟩
      rw [← hull] at hz
      obtain ⟨x,h,rfl⟩ := hz
      exact ⟨x,(hx x).mpr ⟨s,hs,h⟩,rfl⟩

theorem fiveRegions_iff (T : Set Plane) :
    FiveRegions T ↔ ∃ P : Set Plane, ∃ f : Fin 5 → (Plane ≃ᵢ Plane), Dissects T P f := by
  classical
  constructor
  · rintro ⟨A,ha,hp,hc,hu,hi⟩
    have hfin := Set.finite_of_ncard_ne_zero (show A.ncard ≠ 0 by rw [ha]; decide)
    let _ := hfin.fintype
    have size : Fintype.card A = 5 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,ha]
    let e : Fin 5 ≃ A := (Fintype.equivFinOfCardEq size).symm
    let X (i) := (e i).val
    have member (i) : X i ∈ A := (e i).property
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun i => hc _ (member 0) _ (member i))
    refine ⟨X 0,f,(piece_iff _).mp (hp _ (member 0)),?_,?_⟩
    · simp_rw [hf]
      rw [← hu]
      ext z
      rw [Set.mem_iUnion,Set.mem_sUnion]
      constructor
      · rintro ⟨i,h⟩
        exact ⟨_,member i,h⟩
      · rintro ⟨Y,hY,hz⟩
        obtain ⟨i,h⟩ := e.surjective ⟨Y,hY⟩
        refine ⟨i,?_⟩
        change z ∈ (e i).val
        rw [h]
        exact hz
    · intro i j ne
      rw [hf,hf]
      exact Set.disjoint_left.mpr fun {z} hi' hj' =>
        ne (e.injective (Subtype.ext (hi _ (member i) _ (member j) z hi' hj')))
  · rintro ⟨P,f,hp,hu,hd⟩
    let X (i) := f i '' P
    have moved (i) : Piece (X i) := ((piece_iff _).mpr hp).move (f i)
    have inj : Function.Injective X := by
      intro i j eq
      by_contra h
      obtain ⟨z,hz⟩ := (moved i).thick
      have h' : z ∈ interior (X j) := eq ▸ hz
      exact Set.disjoint_left.mp (hd h) hz h'
    refine ⟨Set.range X,?_,?_,?_,(Set.sUnion_range X).trans hu,?_⟩
    · rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
    · rintro _ ⟨i,rfl⟩
      exact moved i
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      refine ⟨(f i).symm.trans (f j),?_⟩
      change ((f i).symm.trans (f j)) '' (f i '' P) = f j '' P
      rw [Set.image_image]
      congr 1
      funext z
      change f j ((f i).symm (f i z)) = _
      rw [(f i).symm_apply_apply]
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ z hi hj
      by_cases h : i = j
      · exact congrArg X h
      exact (Set.disjoint_left.mp (hd h) hi hj).elim

theorem statement_iff (n : ℕ) : FiveRegions (polygon n) ↔ Five n :=
  fiveRegions_iff _

#check Hepta.Review.statement_iff
#print axioms Hepta.Review.piece_iff
#print axioms Hepta.Review.fiveRegions_iff
#print axioms Hepta.Review.statement_iff

end Hepta.Review
