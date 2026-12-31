module

public import Poly.BoardsKey
public import Poly.Sector
public import Poly.Tiling

@[expose] public section

/-! A triangular grid inside each closed sector. All lengths are normalized
by the circumradius, so the grid step is 1/m. The first diagonal chooses
a board, and the other one chooses whether the coordinates are swapped. -/

noncomputable section
namespace Poly.Boards
open Set Hepta

abbrev XY := ℝ × ℝ

def base : Set XY := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def slant : XY ≃ₗ[ℝ] XY where
  toFun p := (p.1 + p.2 / 2, p.2 / 2)
  invFun q := (q.1 - q.2, 2 * q.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  left_inv p := by
    ext <;> simp
    ring
  right_inv q := by ext <;> simp

/-- The two closed reference triangles in a unit square, before swapping. -/
def smallMap (b : Bool) : XY ≃ᵃ[ℝ] XY :=
  if b then slant.toAffineEquiv.trans
    ((LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv.trans
       (AffineEquiv.constVSub ℝ ((1,1) : XY)))
  else slant.toAffineEquiv

theorem smallMap_lower (p : XY) :
    smallMap false p = (p.1+p.2/2, p.2/2) := rfl

theorem smallMap_upper (p : XY) :
    smallMap true p = (1-p.2/2, 1-(p.1+p.2/2)) := rfl

namespace Mesh

variable (m : ℕ) [NeZero m]

theorem mesh_pos : 0 < (m : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

def locate (q : Key) (s : Bool) (p : XY) : XY :=
  let x := (q.x + p.1) / m
  let y := (q.y + p.2) / m
  if s then (y, x) else (x, y)

def gridMap (q : Key) (s : Bool) : XY ≃ᵃ[ℝ] XY :=
  let tr := AffineEquiv.constVAdd ℝ XY ((q.x : ℝ), (q.y : ℝ))
  let scale := (LinearEquiv.smulOfNeZero ℝ XY (1/m) (div_ne_zero one_ne_zero (mesh_pos m).ne')).toAffineEquiv
  let orient := if s then (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv
                else AffineEquiv.refl ℝ XY
  (tr.trans scale).trans orient

private theorem gridMap_apply (q : Key) (s : Bool) (p : XY) :
    gridMap m q s p = locate m q s p := by
  cases s
  · change ((1/m : ℝ) * (q.x + p.1), (1/m : ℝ) * (q.y + p.2)) =
      ((q.x + p.1) / m, (q.y + p.2) / m)
    ext <;> dsimp <;> ring
  · change ((1/m : ℝ) * (q.y + p.2), (1/m : ℝ) * (q.x + p.1)) =
      ((q.y + p.2) / m, (q.x + p.1) / m)
    ext <;> dsimp <;> ring

variable {n : ℕ}

/-- The affine embedding of one small triangle in a specified sector. -/
def place (hn : 3 ≤ n) (i : Fin n) (q : Key) (s : Bool) : XY ≃ᵃ[ℝ] ℂ :=
  ((smallMap q.upper).trans (gridMap m q s)).trans (secEquiv hn i).toLinearEquiv.toAffineEquiv

theorem place_apply (hn : 3 ≤ n) (i : Fin n) (q : Key) (s : Bool) (p : XY) :
    place m hn i q s p = secEquiv hn i (locate m q s (smallMap q.upper p)) := by
  rw [← gridMap_apply]
  rfl

def tile (hn : 3 ≤ n) (i : Fin n) (q : Key) (s : Bool) : Set ℂ :=
  place m hn i q s '' base

theorem tile_triangle (hn : 3 ≤ n) (i : Fin n) (q : Key) (s : Bool) :
    tile m hn i q s = convexHull ℝ (place m hn i q s '' {(0,0), (1,0), (0,1)}) := by
  rw [tile, base, sec_ref_triangle]
  exact (place m hn i q s).toAffineMap.image_convexHull _

theorem tile_interior (hn : 3 ≤ n) (i : Fin n) (q : Key) (s : Bool) :
    interior (tile m hn i q s) = place m hn i q s '' interior base := by
  exact ((place m hn i q s).toContinuousAffineEquiv.toHomeomorph.image_interior base).symm

theorem tile_cell (hn : 3 ≤ n) (i : Fin n) (q : Key) (s : Bool) :
    Cell (tile m hn i q s) := by
  refine ⟨⟨_, ?_, tile_triangle m hn i q s⟩, ?_⟩
  · exact (by simp : ({(0,0), (1,0), (0,1)} : Set XY).Finite).image _
  · rw [tile_interior, base, sec_ref_interior]
    exact Nonempty.image _ ⟨(1/3,1/3), by norm_num⟩

variable {G R : Type} (key : G → R → Key)

def atom (hn : 3 ≤ n) (i : Fin n) (g : G × R × Bool) : Set ℂ :=
  tile m hn i (key g.1 g.2.1) g.2.2

theorem atom_cell (hn : 3 ≤ n) (i : Fin n) (g : G × R × Bool) :
    Cell (atom m key hn i g) := tile_cell m hn i _ _

private theorem small_closed (b : Bool) (p : XY) (hp : p ∈ base) :
    0 ≤ (smallMap b p).2 ∧ (smallMap b p).2 ≤ (smallMap b p).1 ∧
    (smallMap b p).1 ≤ 1 ∧
    (smallMap b p).1 + (smallMap b p).2 ≤ (if b then 2 else 1) := by
  rcases hp with ⟨hx, hy, hs⟩
  cases b <;> simp only [smallMap_lower, smallMap_upper, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem small_open (b : Bool) (p : XY) (hp : p ∈ interior base) :
    0 < (smallMap b p).2 ∧ (smallMap b p).2 < (smallMap b p).1 ∧
    (smallMap b p).1 < 1 ∧
    (if b then 1 < (smallMap b p).1 + (smallMap b p).2
     else (smallMap b p).1 + (smallMap b p).2 < 1) := by
  rw [base, sec_ref_interior] at hp
  rcases hp with ⟨hx, hy, hs⟩
  cases b <;> simp only [smallMap_lower, smallMap_upper, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem tile_sub (hn : 3 ≤ n) (i : Fin n) {q : Key} (s : Bool) (hq : q.Fits m) :
    tile m hn i q s ⊆ sec n i := by
  rintro _ ⟨p, hp, rfl⟩
  rw [place_apply, secEquiv_mem_sec]
  obtain ⟨ha, hb, _, hc⟩ := small_closed q.upper p hp
  have hx : 0 ≤ (q.x : ℝ) := by exact_mod_cast hq.1
  have hy : 0 ≤ (q.y : ℝ) := by exact_mod_cast hq.2.1
  have hsum : (q.x : ℝ) + q.y + (if q.upper then 2 else 1) ≤ m := by
    have hs := hq.2.2
    have h : q.x + q.y + (if q.upper then 2 else 1) ≤ m := by
      cases e : q.upper <;> simp [e] at hs ⊢ <;> omega
    exact_mod_cast h
  have hm : 0 < (m : ℝ) := mesh_pos m
  cases s <;> simp only [locate, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨div_nonneg (by linarith) hm.le, div_nonneg (by linarith) hm.le, ?_⟩ <;>
    rw [← add_div, div_le_iff₀ hm] <;> linarith

/-- An interior point records its integer square, the board and the swap. -/
def readKey (p : XY) : Key × Bool :=
  let x := m*p.1
  let y := m*p.2
  let a := x - ⌊x⌋
  let b := y - ⌊y⌋
  let upper := decide (1 < a+b)
  if a < b then (⟨upper, ⌊y⌋, ⌊x⌋⟩, true)
  else (⟨upper, ⌊x⌋, ⌊y⌋⟩, false)

private theorem readKey_locate (q : Key) (s : Bool) (z : XY)
    (ha : 0 < z.2) (hb : z.2 < z.1) (hc : z.1 < 1)
    (hd : if q.upper then 1 < z.1 + z.2 else z.1 + z.2 < 1) :
    readKey m (locate m q s z) = (q, s) := by
  have hx : ⌊(q.x : ℝ) + z.1⌋ = q.x := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hy : ⌊(q.y : ℝ) + z.2⌋ = q.y := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have he (x : ℝ) : (m : ℝ) * (x / m) = x := mul_div_cancel₀ _ (mesh_pos m).ne'
  have hu : decide (1 < z.1 + z.2) = q.upper := by
    cases h : q.upper <;> simp [h] at hd ⊢ <;> linarith
  cases s <;> simp only [locate, readKey, Bool.false_eq_true, ↓reduceIte, he,
    hx, hy, add_sub_cancel_left]
  · rw [ite_eq_right hb.not_gt, hu]
  · rw [ite_eq_left hb, add_comm z.2 z.1, hu]


private theorem tile_read (hn : 3 ≤ n) (i : Fin n) (q : Key) (s : Bool)
    {z : ℂ} (hz : z ∈ interior (tile m hn i q s)) :
    readKey m ((secEquiv hn i).symm z) = (q, s) := by
  rw [tile_interior] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  rw [place_apply, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨ha, hb, hc, hd⟩ := small_open q.upper p hp
  exact readKey_locate m q s _ ha hb hc hd

private theorem atoms_apart (hpack : Packed m key) (hn : 3 ≤ n) (i : Fin n) :
    Pairwise fun g h => Disjoint (interior (atom m key hn i g)) (interior (atom m key hn i h)) := by
  rintro ⟨g,r,s⟩ ⟨g',r',s'⟩ hne
  apply disjoint_left.mpr
  intro z hz hz'
  have h := (tile_read m hn i (key g r) s hz).symm.trans
    (tile_read m hn i (key g' r') s' hz')
  obtain ⟨he, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := hpack.inj he
  exact hne rfl

omit [NeZero m] in
/-- In a fixed coordinate order, fractional parts choose between the
lower and upper square halves. Points on a diagonal can use either side. -/
private theorem ordered_cover {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y < m)
    (ho : y - ⌊y⌋ ≤ x - ⌊x⌋) :
    ∃ (q : Key) (p : XY), q.Fits m ∧ p ∈ base ∧
      q.x + (smallMap q.upper p).1 = x ∧ q.y + (smallMap q.upper p).2 = y := by
  have hx' := Int.floor_le x
  have hy' := Int.floor_le y
  have hx'' := Int.lt_floor_add_one x
  have hi := Int.floor_nonneg.mpr hx
  have hj := Int.floor_nonneg.mpr hy
  by_cases hb : x - ⌊x⌋ + (y - ⌊y⌋) ≤ 1
  · have hm : ⌊x⌋ + ⌊y⌋ < m := by
      exact_mod_cast (show (⌊x⌋ : ℝ) + ⌊y⌋ < m by linarith)
    refine ⟨⟨false, ⌊x⌋, ⌊y⌋⟩, (x-⌊x⌋-(y-⌊y⌋), 2*(y-⌊y⌋)),
      ⟨hi, hj, hm⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      dsimp only [smallMap_lower] <;> linarith
  · have hm : ⌊x⌋ + ⌊y⌋ < (m : ℤ) - 1 := by
      exact_mod_cast (show (⌊x⌋ : ℝ) + ⌊y⌋ < (m : ℝ) - 1 by linarith)
    refine ⟨⟨true, ⌊x⌋, ⌊y⌋⟩, (x-⌊x⌋-(y-⌊y⌋), 2*(1-(x-⌊x⌋))),
      ⟨hi, hj, hm⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      dsimp only [smallMap_upper] <;> linarith

private theorem grid_cover {p : XY} (hp : p ∈ interior base) :
    ∃ (q : Key) (s : Bool) (v : XY), q.Fits m ∧ v ∈ base ∧ locate m q s (smallMap q.upper v) = p := by
  rw [base, sec_ref_interior] at hp
  obtain ⟨hx, hy, hs⟩ := hp
  have hm : 0 < (m : ℝ) := mesh_pos m
  have hu : 0 ≤ m*p.1 := mul_nonneg hm.le hx.le
  have hv : 0 ≤ m*p.2 := mul_nonneg hm.le hy.le
  have ht := mul_lt_mul_of_pos_left hs hm
  rcases le_total (m*p.2 - ⌊m*p.2⌋) (m*p.1 - ⌊m*p.1⌋) with h | h
  · obtain ⟨q,v,hq,hv',ha,hb⟩ := ordered_cover m hu hv (by linarith) h
    refine ⟨q, false, v, hq, hv', ?_⟩
    ext <;> simp [locate, ha, hb, mul_div_cancel_left₀ _ hm.ne']
  · obtain ⟨q,v,hq,hv',ha,hb⟩ := ordered_cover m hv hu (by linarith) h
    refine ⟨q, true, v, hq, hv', ?_⟩
    ext <;> simp [locate, ha, hb, mul_div_cancel_left₀ _ hm.ne']

private theorem atoms_cover_interior (hpack : Packed m key) (hn : 3 ≤ n) (i : Fin n) :
    interior (sec n i) ⊆ ⋃ g, atom m key hn i g := by
  intro z hz
  obtain ⟨p, rfl⟩ := (secEquiv hn i).surjective z
  rw [secEquiv_mem_interior_sec] at hz
  have hp : p ∈ interior base := by rw [base, sec_ref_interior]; exact hz
  obtain ⟨q, s, v, hq, hv, he⟩ := grid_cover m hp
  obtain ⟨⟨g, r⟩, hgr, _⟩ := (hpack.exact_cover q).mp hq
  refine mem_iUnion.mpr ⟨(g, r, s), ?_⟩
  change key g r = q at hgr
  simp only [atom, hgr]
  refine ⟨v, hv, ?_⟩
  rw [place_apply, he]

variable [Finite G] [Finite R]

/-- A verified packing gives an exact tiling of each closed sector. -/
theorem atom_tiling (hpack : Packed m key) (hn : 3 ≤ n) (i : Fin n) :
    Tiling (sec n i) (atom m key hn i) := by
  refine ⟨Subset.antisymm
    (iUnion_subset fun g => tile_sub m hn i g.2.2 (hpack.fits g.1 g.2.1)) ?_,
    atoms_apart m key hpack hn i⟩
  have hc := (sector_cell hn i).body
  have hh := closure_minimal (atoms_cover_interior m key hpack hn i)
    (isClosed_iUnion_of_finite fun g => (atom_cell m key hn i g).body.closed)
  rwa [hc.convex.closure_interior_eq_closure_of_nonempty_interior hc.thick,
    hc.closed.closure_eq] at hh

theorem grid_tiling (hpack : Packed m key) (hn : 3 ≤ n) :
    Tiling (frame n 1) (fun p : Fin n × G × R × Bool => atom m key hn p.1 p.2) :=
  (sector_tiling hn).bind (B := atom m key hn) (atom_tiling m key hpack hn)

end Mesh
end Poly.Boards
