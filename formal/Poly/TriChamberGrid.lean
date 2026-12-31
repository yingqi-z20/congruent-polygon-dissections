module

public import Poly.TriChamberAxes

@[expose] public section

/-! Divide each triangle of the regular N-grid into its six chambers.
The third coordinate is implicit. On the upper board, subtracting a
fractional triple with sum one from (1,1,1) gives a fractional triple
with sum two. Since 1 + ω + ω² = 0, this operation is negation in ℂ. -/

noncomputable section
namespace Poly.TriChamber
open Set Hepta Complex Common TriBoard Boards
open scoped ComplexConjugate
local notation "ω" => root 3

variable {N : ℕ}

/-- An integer part and a signed fractional triangle. -/
def place (N : ℕ) (q : Key) (z : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ((if q.upper then -z else z) + weight N q)

private def offset (N : ℕ) (q : Key) : Iso :=
  (if q.upper then IsometryEquiv.neg ℂ else IsometryEquiv.refl ℂ).trans
    (IsometryEquiv.addRight (weight N q))

private theorem place_offset (N : ℕ) (q : Key) (z : ℂ) :
    place N q z = (N:ℂ)⁻¹ * offset N q z := by
  cases h : q.upper <;> simp only [place, offset, h, Bool.false_eq_true, ↓reduceIte] <;> rfl

private def moveGrid (hN : 0 < N) (q : Key) : ℂ ≃ₜ ℂ :=
  (offset N q).toHomeomorph.trans (Homeomorph.mulLeft₀ (N:ℂ)⁻¹
    (inv_ne_zero (by exact_mod_cast hN.ne')))

private theorem moveGrid_eq (hN : 0 < N) (q : Key) : ⇑(moveGrid hN q) = place N q := by
  funext z
  exact (place_offset N q z).symm

private theorem coordinates :
    ∃ e : XY ≃ᵃ[ℝ] ℂ, e '' base = frame 3 1 ∧
      ∀ p : XY, e p = 1 + p.1 * (ω-1) + p.2 * (ω^2-1) := by
  have hF : frame 3 1 = TriGrid.tri 1 ω (ω^2) := by
    simpa only [one_mul] using TriGrid.frame_three (show (1:ℂ) ∈ crown 3 1 from rfl)
  have hin := TriGrid.frame_interior (show 3 ≤ (3:ℕ) from le_rfl)
  rw [hF] at hin
  obtain ⟨e, he₀, he₁, he₂⟩ := TriGrid.coordinates hin
  refine ⟨e, (TriGrid.image_base he₀ he₁ he₂).trans hF.symm, ?_⟩
  have he (p : XY) : e p = e.linear p + e 0 := by
    have : e (p + 0) = e.linear p + e 0 := e.map_vadd 0 p
    rwa [add_zero] at this
  have h₁ : e.linear (1,0) = ω - 1 := by
    rw [he, he₀] at he₁
    exact eq_sub_of_add_eq he₁
  have h₂ : e.linear (0,1) = ω^2 - 1 := by
    rw [he, he₀] at he₂
    exact eq_sub_of_add_eq he₂
  intro p
  have hp : p = p.1 • ((1,0) : XY) + p.2 • ((0,1) : XY) := by ext <;> simp
  calc
    e p = e.linear (p.1 • ((1,0) : XY) + p.2 • ((0,1) : XY)) + e 0 := by
      rw [← hp, he p]
    _ = _ := by rw [map_add, map_smul, map_smul, h₁, h₂, he₀, real_smul, real_smul]; ring

private theorem pos_place (hN : 0 < N) (e : XY ≃ᵃ[ℝ] ℂ)
    (he : ∀ p : XY, e p = 1 + p.1 * (ω-1) + p.2 * (ω^2-1))
    (q : Key) (p : XY) : e (TriGrid.pos N q p) = place N q (e p) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  cases h : q.upper <;> simp [he, TriGrid.pos, place, weight, last, h] <;> field_simp
  · ring
  · linear_combination center

/-- First tile by all complete cells of the lattice. -/
theorem whole_grid (hN : 0 < N) :
    Tiling (frame 3 1) (fun i : TriGrid.Index N => place N (TriGrid.key i ()) '' frame 3 1) := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨e, he₀, he⟩ := coordinates
  have hg := TriGrid.grid N e
  simp_rw [image_image, pos_place hN e he] at hg
  rw [← he₀]
  simpa only [image_image] using hg

/-- A fixed order of the three fractional parts. Its six translates
by coordinate permutations give the six closed fundamental triangles. -/
def seed : Set ℂ := Fundamental.triangle (show 3 ≤ (3:ℕ) from le_rfl)

theorem seed_triangle : ∃ x y z : ℂ, seed = TriGrid.tri x y z := by
  rw [seed, Fundamental.triangle, Fan.half_slice, Fan.slice_hull (by norm_num)]
  change ∃ x y z, (Fundamental.base (show 3 ≤ (3:ℕ) by decide)).toLinearMap ''
    convexHull ℝ {(1,0), (0,0), (1/2,1/2)} = TriGrid.tri x y z
  rw [LinearMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton]
  exact ⟨_,_,_,rfl⟩

theorem inside_cell (hN : 0 < N) (q : Key) :
    Tiling (place N q '' frame 3 1) (fun p : Pose => place N q '' (sym 3 p '' seed)) := by
  have h := (Fundamental.full_tiling (show 3 ≤ (3:ℕ) from le_rfl)).homeo (moveGrid hN q)
  rw [moveGrid_eq] at h
  exact h

theorem all_cells (hN : 0 < N) :
    Tiling (frame 3 1) (fun u : TriGrid.Index N × Pose =>
      place N (TriGrid.key u.1 ()) '' (sym 3 u.2 '' seed)) :=
  (whole_grid hN).bind (B := fun i p => place N (TriGrid.key i ()) '' (sym 3 p '' seed))
    (fun i => inside_cell hN (TriGrid.key i ()))

theorem sym_place (N : ℕ) (p : Pose) (q : Key) (z : ℂ) :
    sym 3 p (place N q z) = place N (permute N p q) (sym 3 p z) := by
  have hN : conj (N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by simp
  rw [place, sym_scalar _ hN, sym_add, place, permute_weight, permute_upper]
  split
  · rw [sym_neg]
  · rfl

/-- In a chamber label the integer part is specified *before* permuting
coordinates, so a fixed arm direction picks the same permutation everywhere. -/
def chamber (N : ℕ) (q : Key) (p : Pose) : Set ℂ :=
  sym 3 p '' (place N q '' seed)

theorem chamber_eq (N : ℕ) (q : Key) (p : Pose) :
    chamber N q p = place N (permute N p q) '' (sym 3 p '' seed) := by
  simp only [chamber, image_image, sym_place]

theorem chamber_triangle (N : ℕ) (q : Key) (p : Pose) :
    ∃ x y z : ℂ, chamber N q p = TriGrid.tri x y z := by
  obtain ⟨a,b,c,he⟩ := seed_triangle
  have e : place N q '' seed = TriGrid.shrink N (offset N q '' seed) := by
    simp only [TriGrid.shrink, image_image, place_offset]
  rw [chamber, e, he, TriGrid.tri, iso_hull, image_insert_eq, image_insert_eq, image_singleton]
  rw [TriGrid.shrink_tri, TriGrid.tri, iso_hull, image_insert_eq, image_insert_eq, image_singleton]
  exact ⟨_,_,_,rfl⟩

theorem chamber_cell (hN : 0 < N) (q : Key) (p : Pose) : Cell (chamber N q p) := by
  obtain ⟨x,y,z,he⟩ := chamber_triangle N q p
  refine ⟨⟨_, ?_, he⟩, ?_⟩
  · simp
  · rw [chamber, ← iso_int, ← moveGrid_eq hN, ← Homeomorph.image_interior]
    exact ((Fundamental.triangle_cell (show 3 ≤ (3:ℕ) from le_rfl)).thick.image _).image _

variable {G R : Type} {label : G → R → Key}

abbrev Valid (N : ℕ) := {q : Key // q.Fits N}

def packEquiv (h : Packed N label) : G × R ≃ Valid N :=
  Equiv.ofBijective (fun u => (⟨label u.1 u.2, h.fits u.1 u.2⟩ : Valid N)) (by
    constructor
    · intro u v he
      exact Prod.ext (h.inj (congrArg Subtype.val he)).1 (h.inj (congrArg Subtype.val he)).2
    · rintro ⟨q, hq⟩
      obtain ⟨u, hu, _⟩ := (h.exact_cover q).mp hq
      exact ⟨u, Subtype.ext hu⟩)

def gridEquiv (N : ℕ) : TriGrid.Index N ≃ Valid N :=
  (Equiv.prodUnique _ Unit).symm.trans (packEquiv (TriGrid.packed N))

def permEquiv (N : ℕ) (p : Pose) : Valid N ≃ Valid N :=
  let _ := Fintype.ofEquiv (TriGrid.Index N) (gridEquiv N)
  Equiv.ofBijective (fun u : Valid N => (⟨permute N p u.val, permute_fits p u.property⟩ : Valid N))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Subtype.ext (permute_inj N p (congrArg Subtype.val h)), rfl⟩)

private def boardEquiv (h : Packed N label) (p : Pose) : G × R ≃ TriGrid.Index N :=
  ((packEquiv h).trans (permEquiv N p)).trans (gridEquiv N).symm

private theorem boardEquiv_key (h : Packed N label) (p : Pose) (u : G × R) :
    TriGrid.key (boardEquiv h p u) () = permute N p (label u.1 u.2) :=
  congrArg Subtype.val ((gridEquiv N).apply_symm_apply (permEquiv N p (packEquiv h u)))

private def tags (h : Packed N label) : (G × R) × Pose ≃ TriGrid.Index N × Pose where
  toFun u := (boardEquiv h u.2 u.1, u.2)
  invFun v := ((boardEquiv h v.2).symm v.1, v.2)
  left_inv u := by simp
  right_inv v := by simp

/-- A packing of the two integer boards indexes all closed chambers
with their full set of six permutations. -/
theorem chambers (hN : 0 < N) (h : Packed N label) :
    Tiling (frame 3 1)
      (fun u : (G × R) × Pose => chamber N (label u.1.1 u.1.2) u.2) := by
  have hg := (all_cells hN).reindex (tags h)
  change Tiling _ (fun u : (G × R) × Pose =>
    place N (TriGrid.key (boardEquiv h u.2 u.1) ()) '' (sym 3 u.2 '' seed)) at hg
  simpa only [boardEquiv_key, ← chamber_eq] using hg

end Poly.TriChamber
