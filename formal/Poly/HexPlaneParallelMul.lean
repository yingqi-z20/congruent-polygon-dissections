module

public import Poly.HexPlaneParallel
public import Poly.HexStripSubdivide

@[expose] public section

/-! Each strip is narrowed along the common sweep. For a fixed subdivision
index the same translation works for every component of the prototype. -/

noncomputable section
namespace Poly
open Hepta Set HexStrip

variable {P : Set ℂ} {n p r t : ℕ}

theorem HexStrip.Strip.narrow (S : Strip P) (ht : 0 < t) :
    ∃ Q : Set ℂ, ∃ R : Strip Q, R.w = (1/(t:ℝ)) • S.w ∧ Region Q ∧
      (interior Q).Nonempty ∧ Q ⊆ P ∧
      Tiling P (fun i : Fin t => translation S.w i '' Q) := by
  let a : ℝ := 1/t
  let u := a • S.w
  have ha : 0 < a := one_div_pos.mpr (by exact_mod_cast ht)
  have hu : u ≠ 0 := smul_ne_zero ha.ne' S.wn
  have hv (l : Fin S.m) : height u (S.p (l.val+1)-S.p l.val) ≠ 0 := by
    rw [show u = a • S.w from rfl,height_scale_axis]
    exact div_ne_zero (S.nonparallel l) ha.ne'
  let C (l : Fin S.m) := para (S.p l.val) u (S.p (l.val+1)-S.p l.val)
  have hc (l) : Cell (C l) := para_cell _ hu (hv l)
  have h := S.tiling.bind (B := fun l (i : Fin t) => translation S.w i '' C l)
    (fun l => split_para ht S.wn (S.nonparallel l) _)
  let o : Fin t := ⟨0,ht⟩
  have e (Q : Set ℂ) : translation S.w o '' Q = Q := by
    ext x
    simp [translation,o]
  have ts : Tiling (⋃ l, C l) C := by
    refine ⟨rfl,fun l l' hne => ?_⟩
    have d := h.apart (show (l,o) ≠ (l',o) from fun e => hne (congrArg Prod.fst e))
    simpa only [e] using d
  have tt : Tiling P (fun i : Fin t => translation S.w i '' (⋃ l, C l)) := by
    simp_rw [image_iUnion]
    exact Tiling.group (B := fun (i : Fin t) l => translation S.w i '' C l)
      (h.reindex (Equiv.prodComm _ _)) (fun _ l => ((region_cell (hc l)).image _).closed)
  let l : Fin S.m := ⟨0,S.pos⟩
  exact ⟨_,⟨S.m,S.pos,S.p,u,hu,hv,ts⟩,rfl,region_iUnion (fun l => region_cell (hc l)),
    (hc l).thick.mono (interior_mono (ts.sub l)),by simpa only [e] using tt.sub o,tt⟩

theorem ParallelStrips.narrow (H : ParallelStrips P r) (hp : (interior P).Nonempty) (ht : 0 < t) :
    ∃ Q : Set ℂ, ∃ R : ParallelStrips Q r, R.w = (1/(t:ℝ)) • H.w ∧ Region Q ∧
      (interior Q).Nonempty ∧ Tiling P (fun i : Fin t => translation H.w i '' Q) := by
  choose C S hs hc he hsub ht' using fun j => (H.S j).narrow ht
  have hw : (1/(t:ℝ)) • H.w ≠ 0 := smul_ne_zero
    (one_div_ne_zero (by exact_mod_cast ht.ne')) H.wn
  have e (j) : (S j).w = (1/(t:ℝ)) • H.w := by rw [hs,H.same]
  have ts : Tiling (⋃ j, C j) C :=
    ⟨rfl,fun i j hij => (H.tiling.apart hij).mono
      (interior_mono (hsub i)) (interior_mono (hsub j))⟩
  obtain ⟨x,hx⟩ := hp
  obtain ⟨j,_⟩ := mem_iUnion.mp
    (show x ∈ ⋃ j, H.Q j by rw [H.tiling.cover]; exact interior_subset hx)
  refine ⟨_,⟨C,S,_,hw,e,ts⟩,rfl,region_iUnion hc,(he j).mono (interior_mono (ts.sub j)),?_⟩
  simp_rw [H.same] at ht'
  have h := H.tiling.bind (B := fun j (i : Fin t) => translation H.w i '' C j) ht'
  simp_rw [image_iUnion]
  exact Tiling.group (B := fun (i : Fin t) j => translation H.w i '' C j)
    (h.reindex (Equiv.prodComm _ _)) (fun _ j => ((hc j).image _).closed)

theorem ParallelDissection.mul (h : ParallelDissection n p r) (ht : 0 < t) :
    ParallelDissection n (p*t) r := by
  obtain ⟨D,⟨H⟩⟩ := h
  obtain ⟨Q,R,_,hr,he,hq⟩ := H.narrow D.thick ht
  let f (z : Fin p × Fin t) := (translation H.w z.2).trans (D.f z.1)
  have ht' : Tiling (frame n 1) (fun z => f z '' Q) := by
    have h' := D.tiling.bind (B := fun a (i : Fin t) =>
      D.f a '' (translation H.w i '' Q)) (fun a => hq.image _)
    simp only [image_image] at h'
    exact h'
  let g := (Fintype.equivFinOfCardEq (show Fintype.card (Fin p × Fin t) = p*t by simp)).symm
  exact ⟨⟨Q,fun i => f (g i),hr,he,(ht'.reindex g).cover,(ht'.reindex g).apart⟩,⟨R⟩⟩

end Poly
