module

public import Poly.TriChamberCount

@[expose] public section

/-! Certify a triangular-lattice dissection by checking where each of the
six chambers of each grid triangle goes. The key of a label records the
cell *after* the local pose has been chosen. A rigid motion changes both
the integer cell and the chamber pose. Reflections are allowed. -/

noncomputable section
namespace Poly.SmallTriangle
open Set Hepta Boards TriChamber

abbrev Label := Key × Pose

/-- A symmetry of the outer triangle followed by a lattice translation. -/
structure Rigid where
  p : Pose
  dx : ℤ
  dy : ℤ

variable {N k t : ℕ}

def shift (r : Rigid) (q : Key) : Key :=
  ⟨q.upper, q.x + r.dx, q.y + r.dy⟩

def Rigid.act (r : Rigid) (N : ℕ) (a : Label) : Label :=
  (shift r (permute N r.p a.1), compose r.p a.2)

def Rigid.iso (r : Rigid) (N : ℕ) : Iso :=
  (Common.sym 3 r.p).trans
    (IsometryEquiv.addRight ((N:ℂ)⁻¹ * displacement (r.dx,r.dy)))

def tile (N : ℕ) (a : Label) : Set ℂ :=
  place N a.1 '' (Common.sym 3 a.2 '' seed)

private theorem weight_shift (N : ℕ) (r : Rigid) (q : Key) :
    weight N (shift r q) = weight N q + displacement (r.dx,r.dy) := by
  cases h : q.upper <;> simp [weight, shift, last, displacement, h] <;> ring

theorem Rigid.image (r : Rigid) (N : ℕ) (a : Label) :
    r.iso N '' tile N a = tile N (r.act N a) := by
  simp only [Rigid.iso, tile, image_image, IsometryEquiv.trans_apply,
    IsometryEquiv.addRight_apply, sym_place, Rigid.act, sym_compose]
  apply image_congr
  intro z _
  rw [place, place, weight_shift]
  simp only [shift, mul_add, add_assoc]
  rfl

private theorem tile_congruent (N : ℕ) (a : Label) :
    ∃ f : Iso, tile N a = f '' TriGrid.shrink N seed := by
  let g := if a.1.upper then IsometryEquiv.neg ℂ else IsometryEquiv.refl ℂ
  let h := IsometryEquiv.addRight ((N:ℂ)⁻¹ * weight N a.1)
  refine ⟨((Common.sym 3 a.2).trans g).trans h,?_⟩
  have hs : starRingEnd ℂ (N:ℂ)⁻¹ = (N:ℂ)⁻¹ := by simp
  simp only [tile, TriGrid.shrink, image_image, IsometryEquiv.trans_apply, sym_scalar _ hs]
  apply image_congr
  intro z _
  cases e : a.1.upper <;> simp only [place, g, h, e, Bool.false_eq_true, ↓reduceIte,
    IsometryEquiv.addRight_apply, IsometryEquiv.neg_apply, mul_add, mul_neg]
  rfl

theorem tile_triangle (N : ℕ) (a : Label) :
    ∃ x y z : ℂ, tile N a = TriGrid.tri x y z := by
  obtain ⟨f,hf⟩ := tile_congruent N a
  obtain ⟨x,y,z,he⟩ := seed_triangle
  rw [hf,he,TriGrid.shrink_tri,TriGrid.tri,iso_hull,
    image_insert_eq,image_insert_eq,image_singleton]
  exact ⟨_,_,_,rfl⟩

theorem tile_cell (hN : 0 < N) (a : Label) : Cell (tile N a) := by
  obtain ⟨x,y,z,he⟩ := tile_triangle N a
  refine ⟨⟨_,by simp,he⟩,?_⟩
  obtain ⟨f,hf⟩ := tile_congruent N a
  rw [hf,← iso_int]
  exact (TriGrid.shrink_cell (Fundamental.triangle_cell (show 3 ≤ (3:ℕ) from le_rfl)) hN).thick.image _

/-- A bijection on labels gives a tiling of the entire *closed* triangle. -/
theorem tiling_of_labels {I : Type} [Fintype I] (hN : 0 < N) (a : I → Label)
    (hc : Fintype.card I = N^2 * 6) (hf : ∀ i, (a i).1.Fits N)
    (hi : Function.Injective a) :
    Tiling (frame 3 1) (fun i => tile N (a i)) := by
  let g : I → Valid N × Pose := fun i => (⟨(a i).1,hf i⟩,(a i).2)
  let eg := Equiv.prodCongr (gridEquiv N) (Equiv.refl Pose)
  let _ := Fintype.ofEquiv _ eg
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro i j h
      exact hi (congrArg (fun u : Valid N × Pose => (u.1.val,u.2)) h)
    · rw [hc, ← Fintype.card_congr eg]
      simp [TriGrid.Index, Pose, sq]
  let e := Equiv.ofBijective g hbij
  have h := (all_cells hN).reindex (e.trans eg.symm)
  have he (i : I) : TriGrid.key ((gridEquiv N).symm (g i).1) () = (a i).1 :=
    congrArg Subtype.val ((gridEquiv N).apply_symm_apply (g i).1)
  change Tiling _ (fun i => tile N (TriGrid.key ((gridEquiv N).symm (g i).1) (), (a i).2)) at h
  simpa only [he] using h

/-- A version of WithTriangles that specifies the actual prototype.
This retains its topology and the relative positions of its two halves. -/
def Realizes (N k t : ℕ) (P : Set ℂ) : Prop :=
  ∃ (D : Dissection 3 k) (C : Fin t → Set ℂ), D.P = P ∧ Tiling D.P C ∧
    ∀ i, (interior (C i)).Nonempty ∧
      (∃ a b c : ℂ, C i = convexHull ℝ {a,b,c}) ∧
      ∃ f : Iso, C i = f '' TriGrid.shrink N seed

theorem Realizes.counted {P : Set ℂ} (h : Realizes N k t P) :
    WithTriangles N k t := by
  obtain ⟨D,C,_,hc,ht⟩ := h
  exact ⟨D,C,hc,ht⟩

/-- Group a fine tiling into congruent pieces while retaining its exact
number of triangles per piece. -/
theorem count_tiles {A I : Type} [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    (hN : 0 < N) (f : A → Iso) (a : I → Label)
    (ht : Tiling (frame 3 1) (fun v : A × I => f v.1 '' tile N (a v.2)))
    (hk : Fintype.card A = k) (hc : Fintype.card I = t) :
    Realizes N k t (⋃ i, tile N (a i)) := by
  let C := fun i => tile N (a i)
  let e := (Fintype.equivFinOfCardEq hk).symm
  let d := (Fintype.equivFinOfCardEq hc).symm
  have hj (i : I) : Cell (C i) := tile_cell hN _
  have hp : Tiling (⋃ i, C i) C := by
    refine ⟨rfl,?_⟩
    intro i j hij
    obtain ⟨r⟩ := ‹Nonempty A›
    have hd := ht.apart (show (r,i) ≠ (r,j) from fun h => hij (congrArg Prod.snd h))
    change Disjoint (interior (f r '' C i)) (interior (f r '' C j)) at hd
    rwa [← iso_int, ← iso_int, disjoint_image_iff (f r).injective] at hd
  have hg : Tiling (frame 3 1) (fun r => f r '' ⋃ i, C i) := by
    simp_rw [image_iUnion]
    exact Tiling.group (B := fun r i => f r '' C i) ht
      (fun r i => ((region_cell (hj i)).image (f r)).closed)
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨⟨⋃ j, C j, fun r => f (e r), region_iUnion (fun j => region_cell (hj j)),
    (hj i).thick.mono (interior_mono (subset_iUnion C i)),
    (hg.reindex e).cover, (hg.reindex e).apart⟩, _, rfl, hp.reindex d,
    fun j => ⟨(hj (d j)).thick, tile_triangle N _, tile_congruent N _⟩⟩

end Poly.SmallTriangle
