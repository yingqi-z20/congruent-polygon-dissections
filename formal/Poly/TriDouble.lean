module

public import Poly.TriDoubleRhombus
public import Poly.TriMacro
public import Poly.TriCover

@[expose] public section

/-! Doubling the odd board using the verified order-48 triangular pattern.
The arm pairing on the 48 reserved triangles is chosen separately for
each direction. Each of the remaining 564 pairs gets two identical
straight covers of a rhombus. -/

namespace Poly.TriBoard
open Set
variable {L m : ℕ} {b : Bool}

namespace Double

private def owner : Macro.Label → Option Macro.Pair
  | .inl _ => none
  | .inr (g,_,_) => some g

private def region (L : ℕ) (b : Bool) (i : Option Macro.Pair) : Set Point :=
  {x | ∃ j, owner j = i ∧ x ∈ tile L b (Macro.pos j)}

private theorem tile_index (hL : 0 < L) {i j : Macro.Label} {x : Point}
    (hi : x ∈ tile L b (Macro.pos i)) (hj : x ∈ tile L b (Macro.pos j)) : i = j :=
  Macro.inj (tile_unique hL hi hj)

private theorem regions_disjoint (hL : 0 < L) (b : Bool) :
    Pairwise fun i j => Disjoint (region L b i) (region L b j) := by
  intro i j hne
  apply disjoint_left.mpr
  rintro x ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
  exact hne (congrArg owner (tile_index hL hu hv))

private theorem regions_cover (hL : 0 < L) (b : Bool) :
    (⋃ i, region L b i) = board (48*L) b := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨_,j,_,hx⟩
    exact tile_sub hL (Macro.fits j) hx
  · intro hx
    obtain ⟨p,v,hp,ht⟩ := in_tile hL hx
    obtain ⟨i,hi⟩ := Macro.onto p v hp
    exact ⟨owner i,i,rfl,hi.symm ▸ ht⟩

private theorem reserved_region (L : ℕ) (b : Bool) :
    region L b none = ⋃ i, shifted (L • Macro.indexed i) (board L b) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨i|⟨g,c,v⟩,hi,hx⟩
    · exact ⟨i,tile_up L b (Macro.indexed i) ▸ hx⟩
    · contradiction
  · rintro ⟨i,hx⟩
    exact ⟨.inl i,rfl,(tile_up L b (Macro.indexed i)).symm ▸ hx⟩

private theorem paired_region (L : ℕ) (b : Bool) (g : Macro.Pair) :
    region L b (some g) =
      ⋃ c, shifted (L • Macro.base g c) (diamond L b (Macro.kind g)) := by
  ext x
  simp only [shifted_diamond, mem_iUnion]
  constructor
  · rintro ⟨i|⟨g',c,v⟩,hi,hx⟩
    · contradiction
    · have hg : g' = g := Option.some.inj hi
      subst g'
      exact ⟨c,v,hx⟩
  · rintro ⟨c,v,hx⟩
    exact ⟨.inr (g,c,v),rfl,hx⟩

private theorem reserved_doubled (hL : 0 < L) (ht : Tiled m (board L b)) :
    Doubled m (4*L) (region L b none) := by
  obtain ⟨G,f,p,hp⟩ := ht
  choose e he using Macro.singles
  rw [reserved_region]
  refine copies_doubled p hp (fun i => L • Macro.indexed i) ?_
    (fun g c => e ((p g).ax c)) ?_
  · intro i j hne
    apply disjoint_left.mpr
    intro x hi hj
    rw [← tile_up] at hi hj
    exact hne (Sum.inl.inj (tile_index (i := .inl i) (j := .inl j) hL hi hj))
  · intro g c i
    rw [he,smul_add,← mul_smul,mul_comm L 4]

private theorem paired_doubled (hL : 0 < L) (hd : 2*m+1 ∣ L) (b : Bool) (g : Macro.Pair) :
    Doubled m (4*L) (region L b (some g)) := by
  obtain ⟨G,f,p,hp,hax⟩ := diamond_cover hd b g
  rw [paired_region]
  let e : Unit × Bool ≃ Bool := ⟨Prod.snd,fun c => ((),c),fun _ => rfl,fun _ => rfl⟩
  refine copies_doubled p hp (fun c => L • Macro.base g c) ?_ (fun _ _ => e) ?_
  · intro c d hne
    apply disjoint_left.mpr
    intro x hi hj
    rw [shifted_diamond] at hi hj
    obtain ⟨v,hv⟩ := mem_iUnion.mp hi
    obtain ⟨w,hw⟩ := mem_iUnion.mp hj
    have he := tile_index (i := .inr (g,c,v)) (j := .inr (g,d,w)) hL hv hw
    exact hne (congrArg (fun u => u.2.1) (Sum.inr.inj he))
  · intro i c u
    change L • Macro.base g true = L • Macro.base g false + (4*L) • vec ((p i).ax c)
    simp only [Macro.base, ite_true, Bool.false_eq_true, ite_false, add_zero, hax,
      smul_add, ← mul_smul, mul_comm L 4]

theorem from_tiled (hL : 0 < L) (hd : 2*m+1 ∣ L) (ht : Tiled m (board L b)) :
    Doubled m (4*L) (board (48*L) b) := by
  rw [← regions_cover hL b]
  refine Doubled.iUnion ?_ (regions_disjoint hL b)
  rintro (_|g)
  · exact reserved_doubled hL ht
  · exact paired_doubled hL hd b g

end Double

/-- An order-L tiling of each of the two odd boards yields paired tilings
of both order-48L boards with common pairing displacement 4L. -/
theorem doubled_boards (hL : 0 < L) (_hm : 1 ≤ m) (hd : 2*m+1 ∣ L)
    (ht : ∀ b, Tiled m (board L b)) : ∀ b, Doubled m (4*L) (board (48*L) b) :=
  fun b => Double.from_tiled hL hd (ht b)

end Poly.TriBoard
