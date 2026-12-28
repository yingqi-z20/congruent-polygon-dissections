module
public import Hepta.SieveProbe

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Function Matrix Module Finset
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m) {L : Layout 7}
variable {I K : Type} [Fintype I] [Fintype K]

def snapshot (u : Circle) {p : ℂ} (w : Germ L p) (t : Iso) : Profile m :=
  fun v => bit (w.piece (t.trans (viewIso (translateView u (D.col v))).symm))

def contains (L : Layout 7) (S : Submodule ℂ (Profile m)) : Prop :=
  ∀ (u : Circle) {p : ℂ} (w : Germ L p) (t : Iso), D.snapshot u w t ∈ S

theorem tips_mem {S : Submodule ℂ (Profile m)} (hs : D.contains L S) (u j z) :
    (fun v => ((L.boundary j (translateView u (D.col v))).coeff z:ℂ)) ∈ S := by
  let V (v : Deck m) := translateView u (D.col v)
  let P v := view (V v) L.P
  obtain ⟨p,hp⟩ := L.full
  obtain ⟨w⟩ := Germ.exists_germ L (interior_subset hp)
  have side (d e : ℂ) (he : (e/d).im ≠ 0) :
      (fun v => (bit (Touch (P v) z d e):ℂ)) ∈ S := by
    obtain ⟨t,ht⟩ := w.probe_views V z he
    have h : (fun v => (bit (Touch (P v) z d e):ℂ)) = D.snapshot u w t := by
      funext v
      change _ = (bit (w.piece (t.trans (viewIso (V v)).symm)):ℂ)
      rw [ht]
    rw [h]
    exact hs _ _ _
  have edge (d : ℂ) (hd : d ≠ 0) : (fun v => (jump (P v) z d:ℂ)) ∈ S := by
    have h := S.sub_mem (side _ _ (left_ne hd)) (side _ _ (right_ne hd))
    simpa only [jump,Int.cast_sub,Pi.sub_def] using h
  have hd := rayDir_ne (by decide : 5 ≤ 7) j
  have h := S.neg_mem (S.add_mem (edge _ hd) (edge _ (neg_ne_zero.mpr hd)))
  simp only [Layout.boundary, (L.shape.viewed _).coeff hd,tip,Int.cast_neg,Int.cast_add]
  exact h

theorem inherit_space (hg : L.realizes g) (h7 : 7 ∣ m)
    {T : Submodule ℂ (Profile m)} (ht : D.contains L T) :
    ∃ S : Submodule ℂ (Profile m), 4 * groups m ≤ finrank ℂ S ∧ ∀ f ∈ S,
      ∃ v r, D.Strand (fun j => pick j f) (fun j => pick j v) (fun j => pick j r) ∧
        f ∈ T ∧ v ∈ T ∧ r ∈ T := by
  classical
  obtain ⟨Q,hq⟩ := T.exists_isCompl
  let B := LinearMap.toMatrix' (Q.projection T hq.symm)
  have he (x : Profile m) : B *ᵥ x = 0 ↔ x ∈ T := by
    unfold B
    rw [LinearMap.toMatrix'_mulVec,← LinearMap.mem_ker,Submodule.ker_projection]
  obtain ⟨S,hs,ha⟩ := D.constrained hg h7 B (fun u j z => (he _).mpr (D.tips_mem ht u j z))
  refine ⟨S,hs,fun f hf => ?_⟩
  obtain ⟨v,r,hd,hf,hv,hr⟩ := ha f hf
  exact ⟨v,r,hd,(he _).mp hf,(he _).mp hv,(he _).mp hr⟩

end Hepta.Diagram

