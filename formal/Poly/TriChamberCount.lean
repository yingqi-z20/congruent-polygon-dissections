module

public import Poly.TriChamber
public import Poly.TriGridCompose

@[expose] public section

/-! Keep the number of triangles in each prototype, as well as their
common shape. An order-N grid has N² cells, and each contributes six
chambers to the full dissection. -/

noncomputable section
namespace Poly
open Set Hepta

namespace TriChamber
open TriBoard Boards Common

variable {N m k t s : ℕ} {G I : Type} {u : G → Bool} {p : G → Piece}

/-- Each of the k congruent pieces is itself made of t congruent,
nondegenerate triangles with disjoint interiors. -/
def WithTriangles (N k t : ℕ) : Prop :=
  ∃ (D : Dissection 3 k) (C : Fin t → Set ℂ), Tiling D.P C ∧
    ∀ i, (interior (C i)).Nonempty ∧
      (∃ a b c : ℂ, C i = convexHull ℝ {a,b,c}) ∧
      ∃ f : Iso, C i = f '' TriGrid.shrink N seed

theorem WithTriangles.splits (ht : WithTriangles N k t) : Splits 3 k := by
  obtain ⟨D,_⟩ := ht
  exact ⟨D⟩

/-- A square refinement changes the scale but preserves the number of
triangles making up a single piece. -/
theorem WithTriangles.mul_square {h : ℕ} (ht : WithTriangles N k t) (hh : 0 < h) :
    WithTriangles (N*h) (k*h^2) t := by
  obtain ⟨D,C,hC,htri⟩ := ht
  obtain ⟨E,hE⟩ := triangle_refine_square hh D
  have hs : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let u := Homeomorph.mulLeft₀ (h:ℂ) hs
  refine ⟨E,fun i => TriGrid.shrink h (C i),?_,?_⟩
  · rw [hE]
    exact hC.homeo u.symm
  intro i
  obtain ⟨hi,⟨a,b,c,he⟩,f,hf⟩ := htri i
  dsimp only
  refine ⟨?_,?_,scaledIso hs f,?_⟩
  · change (interior (u.symm '' C i)).Nonempty
    rw [← u.symm.image_interior]
    exact hi.image _
  · rw [he]
    exact ⟨_,_,_,TriGrid.shrink_tri a b c h⟩
  · have hx : TriGrid.shrink (N*h) seed = u.symm '' TriGrid.shrink N seed := by
      simp only [TriGrid.shrink,image_image,Nat.cast_mul,mul_inv_rev,mul_assoc]
      rfl
    rw [hx,hf]
    change u.symm '' (f '' TriGrid.shrink N seed) = _
    rw [image_image,image_image]
    apply image_congr
    intro z _
    change _ = u.symm (f (u (u.symm z)))
    rw [u.apply_symm_apply]

theorem chamber_congruent (N : ℕ) (q : Key) (p : Pose) :
    ∃ f : Iso, chamber N q p = f '' TriGrid.shrink N seed := by
  let a := if q.upper then IsometryEquiv.neg ℂ else IsometryEquiv.refl ℂ
  let b := IsometryEquiv.addRight ((N:ℂ)⁻¹ * weight N q)
  refine ⟨(a.trans b).trans (sym 3 p), ?_⟩
  simp only [chamber,TriGrid.shrink,image_image,IsometryEquiv.trans_apply]
  apply image_congr
  intro z _
  cases h : q.upper <;> simp only [place,a,b,h,Bool.false_eq_true,↓reduceIte,
    IsometryEquiv.addRight_apply,IsometryEquiv.neg_apply,mul_add,mul_neg]
  rfl

theorem deck_size [Fintype G] (h : Packed N (deck m u p)) :
    Fintype.card G * (2*m+1) = N^2 := by
  have hcard := Fintype.card_congr ((packEquiv h).trans (gridEquiv N).symm)
  simpa [Spot,TriGrid.Index,pow_two] using hcard

theorem deck_count [Fintype G] (h : Packed N (deck m u p)) :
    Fintype.card G = N^2 / (2*m+1) := by
  rw [← deck_size h, Nat.mul_div_cancel _ (by omega)]

private theorem from_cells {A : Type} [Fintype A] [Fintype I] [Nonempty I]
    (hN : 0 < N) (a : A) (f : A → Iso) (x : I → G × Bool)
    (ht : Tiling (frame 3 1) (fun v : A × I => f v.1 '' cell N u p (x v.2)))
    (hk : Fintype.card A = k) (hc : Fintype.card I = t) : WithTriangles N k t := by
  let C := fun i => cell N u p (x i)
  let e := (Fintype.equivFinOfCardEq hk).symm
  let d := (Fintype.equivFinOfCardEq hc).symm
  have hj (i : I) : Cell (C i) := fragment_cell hN _ _ _
  have hp : Tiling (⋃ i, C i) C := by
    refine ⟨rfl,?_⟩
    intro i j hij
    have hd := ht.apart (show (a,i) ≠ (a,j) from fun h => hij (congrArg Prod.snd h))
    change Disjoint (interior (f a '' C i)) (interior (f a '' C j)) at hd
    rwa [← iso_int, ← iso_int, disjoint_image_iff (f a).injective] at hd
  have hg : Tiling (frame 3 1) (fun r => f r '' ⋃ i, C i) := by
    simp_rw [image_iUnion]
    exact Tiling.group (B := fun r i => f r '' C i) ht
      (fun r i => ((region_cell (hj i)).image (f r)).closed)
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨⟨⋃ j, C j, fun r => f (e r), region_iUnion (fun j => region_cell (hj j)),
    (hj i).thick.mono (interior_mono (subset_iUnion C i)),
    (hg.reindex e).cover, (hg.reindex e).apart⟩, _, hp.reindex d,
    fun j => ⟨(hj (d j)).thick, fragment_triangle N _ _ _, chamber_congruent N _ _⟩⟩

theorem odd_count [Fintype G] (hN : 0 < N) (h : Packed N (deck m u p)) :
    WithTriangles N (3*(2*m+1)) (2*(N^2 / (2*m+1))) := by
  let := group_nonempty hN h
  refine from_cells hN (.inl 0) (motion (m := m) N) id (fine hN h) (move_count m) ?_
  rw [Fintype.card_prod,Fintype.card_bool,deck_count h,mul_comm]

theorem paired_count [Fintype G] [Fintype I] (hN : 0 < N) (h : Packed N (deck m u p))
    (e : I × Bool ≃ G × Bool)
    (ht : ∀ i, advance N s '' cell N u p (e (i,false)) = cell N u p (e (i,true))) :
    WithTriangles N (6*(2*m+1)) (N^2 / (2*m+1)) := by
  obtain ⟨g⟩ := group_nonempty hN h
  let : Nonempty I := ⟨(e.symm (g,false)).1⟩
  refine from_cells hN (false,.inl 0) (doubleMotion (m := m) N s) (fun i => e (i,false))
    (double_fine hN h e ht) ?_ ?_
  · rw [Fintype.card_prod,Fintype.card_bool,move_count]
    ring
  · have he := Fintype.card_congr e
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,deck_count h] at he
    omega

end TriChamber

namespace TriBoard
open TriChamber

variable {N m s : ℕ}

/-- The quotients in both triangle counts are exact integers. -/
theorem Tiled.dvd_square (h : ∀ b, Tiled m (board N b)) : 2*m+1 ∣ N^2 := by
  obtain ⟨G,_,p,hp⟩ := h false
  obtain ⟨H,_,q,hq⟩ := h true
  rw [← deck_size (combined hp hq)]
  exact dvd_mul_left _ _

theorem Tiled.triangles (hN : 0 < N) (h : ∀ b, Tiled m (board N b)) :
    WithTriangles N (3*(2*m+1)) (2*(N^2 / (2*m+1))) := by
  obtain ⟨G,_,p,hp⟩ := h false
  obtain ⟨H,_,q,hq⟩ := h true
  exact odd_count hN (combined hp hq)

theorem Doubled.triangles (hN : 0 < N) (h : ∀ b, Doubled m s (board N b)) :
    WithTriangles N (6*(2*m+1)) (N^2 / (2*m+1)) := by
  obtain ⟨G,_,p,hp,I,_,e,he⟩ := h false
  obtain ⟨H,_,q,hq,J,_,f,hf⟩ := h true
  refine paired_count (s := s) hN (combined hp hq) (combinePairs e f) ?_
  rintro (i|i)
  · exact paired_shift N s false p (e (i,false)) (e (i,true)) (he i)
  · exact paired_shift N s true q (f (i,false)) (f (i,true)) (hf i)

end TriBoard
end Poly
