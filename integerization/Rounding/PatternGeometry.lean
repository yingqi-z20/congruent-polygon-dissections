module

public import Rounding.PatternIso
public import Rounding.LayerFrame
public import Rounding.RuleIso

@[expose] public section
/-! Pull back the whole graph in the frame of each root. -/
noncomputable section
namespace Rounding.Pattern.Symmetry
open scoped Classical
open MeasureTheory

variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H]
    [Fintype I] [Fintype S] [Fintype T] [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} {P : Pattern Γ I S T} {sym : P.Symmetry H D} {d B C L : ℕ}
    {X : sym.Geometry d} {f w W : I → ℂ → ℝ} {z : ℂ} {p : ℕ → Size} {ε : ℝ}

namespace Geometry
variable (X) {y : ℂ}
def capacity (_P : Pattern Γ I S T) := Fintype.card (S ⊕ T) + Fintype.card I

def minimum : ℕ := Lattice.bound X.π X.discrete (capacity P) (X.R+X.R)
    (Finset.univ.image P.v) X.K

theorem capacity_le : capacity P ≤ X.minimum := Lattice.le_bound ..

def pull (hy : y ∈ D) (U : Orbit.Iso (P.graph z) (P.graph y)) :
    Lattice.Component (P.graph z) X.π (capacity P) (X.R+X.R)
      (Finset.univ.image P.v) X.K where
  x x := (U.vertex x).val.2
  width x w := by
    rw [AddSubgroup.coe_sub,← add_sub_add_left_eq_sub _ _ y]
    exact (norm_sub_le _ _).trans
      (add_le_add (X.bound _ _ (U.vertex w).property) (X.bound _ _ (U.vertex x).property))
  cover a := by
    obtain ⟨b,hb,u,hu⟩ := X.cover _ (X.add y hy a)
    let w : P.V y := ⟨(u,a+b),by simpa only [AddSubgroup.coe_add,← add_assoc] using hu⟩
    refine ⟨U.vertex.symm w,?_⟩
    rw [U.vertex.apply_symm_apply]
    change X.π (a - (a+b)) = 0
    rw [map_sub,map_add,hb,add_zero,sub_self]
  step e := by
    rw [U.src,U.dst]
    change (U.edge e).val.2 + P.v (U.edge e).val.1 - (U.edge e).val.2 ∈ _
    rw [add_sub_cancel_left]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  route x w := (U.link_iff _ _ _).mpr (X.route _ hy _ _)
  same a := (P.same y a).map U.vertex.symm.toEmbedding
  mem_same a x := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [Equiv.toEmbedding_apply,U.vertex.apply_symm_apply]
      exact (P.mem_same ..).mp hw
    · intro hx
      exact ⟨_,(P.mem_same ..).mpr hx,U.vertex.symm_apply_apply x⟩
  count a := by
    rw [Finset.card_map]
    exact (P.same_card y _).trans (Nat.le_add_right _ _)
  star := P.star z
  mem_star := P.mem_star z
  degree x := (P.star_card z x).trans (Nat.le_add_left _ _)

def component (hz : z ∈ D) (h : H) :=
  X.pull (X.add _ ((sym.stable _ _).mpr hz) 0) (sym.iso z (X.add _ hz) h 0)


def charts (hB : X.minimum ≤ B) (hz : z ∈ D) : Charts (P.graph z) d B :=
  let atRoot (c : P.V z) :=
    ((X.component hz (axes sym (z + (c.val.2:ℂ)) c.val.1)).chart X.onto X.discrete hB).charts
  { pos := ((X.component hz 1).chart X.onto X.discrete hB).pos
    π c := (atRoot c).π c
    origin c := (atRoot c).origin c
    onto c := (atRoot c).onto c
    span c := (atRoot c).span c
    short c := (atRoot c).short c
    fiber c := (atRoot c).fiber c
    mem_fiber c := (atRoot c).mem_fiber c
    fiber_card c := (atRoot c).fiber_card c
    star := P.star z
    mem_star := P.mem_star z
    degree x := (P.star_card z x).trans ((Nat.le_add_left _ _).trans (X.capacity_le.trans hB)) }

abbrev atlas (hB : X.minimum ≤ B) (z : ℂ) (hz : z ∈ D) :=
  (X.charts hB hz).atlas

theorem chart_at (hB : X.minimum ≤ B) (hz : z ∈ D) (c x : P.V z) :
    (X.atlas hB z hz).π c x =
      X.grid (axes sym (z + (c.val.2:ℂ))) c.val.1 x.val.1 (x.val.2 - c.val.2) := by
  let h := axes sym (z + (c.val.2:ℂ)) c.val.1
  let U := sym.iso z (X.add z hz) h 0
  change X.π (U.vertex x).val.2 - X.π (U.vertex c).val.2 = _
  rw [← map_sub]
  unfold grid
  apply congrArg X.π
  dsimp only [U,h]
  rw [sym.iso_vertex,sym.iso_vertex]
  simp only [sub_zero,map_sub]
  abel

theorem dist (hB : X.minimum ≤ B) (hz : z ∈ D) (x y : P.V z) (k : ℕ) :
    (X.atlas hB z hz).ρ x y ≤ k ↔ (P.graph z).Link x y k :=
  (X.charts hB hz).le_iff_link x y k

variable [Fintype H]

theorem chart_eq (hB : X.minimum ≤ B) (hz : z ∈ D) (h : H) (b : Γ)
    (hz' : sym.g h z + (b:ℂ) ∈ D) (c x : P.V z) :
    let U := sym.iso z (X.add z hz) h b
    (X.atlas hB z hz).π c x =
      (X.atlas hB _ hz').π (U.vertex c) (U.vertex x) := by
  dsimp only
  rw [X.chart_at,X.chart_at,sym.vertex_coord,sym.iso_vertex,sym.iso_vertex]
  simp only [sub_sub_sub_cancel_right]
  refine Eq.trans (X.grid_move (X.add z hz _) h c.val.1 x.val.1 (x.val.2 - c.val.2)).symm ?_
  congr 1
  rw [map_sub]
  abel

end Geometry
end Rounding.Pattern.Symmetry
