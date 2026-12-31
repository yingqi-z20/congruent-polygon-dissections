module

public import Poly.RotationMultiplicity
public import Hepta.Bend

@[expose] public section

/-! Normalize each piece by its common positive scale and its own centre.
Each normalized region is an arbitrary rotation of one of two fixed
regions, which are mirror images of each other. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex Filter
open scoped ComplexConjugate Topology

variable {n k : ℕ} {P : Set ℂ} {D : Dissection n k} {c u v z : ℂ} {w : ℝ}

def view (c : ℂ) (w : ℝ) (P : Set ℂ) : Set ℂ := {z | c + (w:ℂ)*z ∈ P}

theorem view_eq (hw : 0 < w) (P : Set ℂ) (c : ℂ) : view c w P =
    (fun z : ℂ => (w:ℂ)⁻¹*z) '' (IsometryEquiv.subRight c '' P) := by
  have hw' := ofReal_ne_zero.mpr hw.ne'
  ext z
  constructor
  · intro hz
    refine ⟨_,⟨_,hz,rfl⟩,?_⟩
    change (w:ℂ)⁻¹ * (c + w*z - c) = z
    rw [add_sub_cancel_left,inv_mul_cancel_left₀ hw']
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change c + (w:ℂ)*((w:ℂ)⁻¹*(x-c)) ∈ P
  rwa [mul_inv_cancel_left₀ hw',add_sub_cancel]

theorem view_hull (hw : 0 < w) (P : Set ℂ) (c : ℂ) :
    convexHull ℝ (view c w P) = view c w (convexHull ℝ P) := by
  rw [view_eq hw,view_eq hw,iso_hull]
  exact ((LinearMap.mulLeft ℝ ((w:ℂ)⁻¹)).image_convexHull _).symm

theorem view_region (hw : 0 < w) (hP : Region P) (c : ℂ) : Region (view c w P) := by
  rw [view_eq hw]
  exact scale_region (hP.image _) (inv_ne_zero (ofReal_ne_zero.mpr hw.ne'))

theorem view_frame (hw : 0 < w) (c : ℂ) (n : ℕ) :
    view c w (IsometryEquiv.addLeft c '' frame n w) = frame n 1 := by
  have hw' := ofReal_ne_zero.mpr hw.ne'
  rw [← scale_frame _ hw']
  ext z
  simp [view,hw']

theorem view_symmetric (_hw : 0 < w) (h : Symmetric n c P) : Symmetric n 0 (view c w P) := by
  intro q hq x hx
  have he := h q hq _ (show c+(w:ℂ)*x ∈ P from hx)
  change c + (w:ℂ)*(0+q*(x-0)) ∈ P
  rw [zero_add,sub_zero,mul_left_comm]
  rwa [add_sub_cancel_left] at he

def block (D : Dissection n k) (c : ℂ) (w : ℝ) (i : Fin k) :=
  view (D.f i c) w (D.part i)

def hand (b : Bool) (P : Set ℂ) : Set ℂ := if b then Hepta.flip P else P

theorem hand_hull (b : Bool) (P : Set ℂ) : convexHull ℝ (hand b P) = hand b (convexHull ℝ P) := by
  cases b
  · rfl
  exact (iso_hull conjLIE.toIsometryEquiv P).symm

theorem hand_region (b : Bool) (h : Region P) : Region (hand b P) := by
  cases b
  · exact h
  exact h.image conjLIE.toIsometryEquiv

theorem hand_symmetric (b : Bool) (h : Symmetric n 0 P) : Symmetric n 0 (hand b P) := by
  cases b
  · exact h
  have he := h.image conjLIE.toIsometryEquiv
  rwa [show conjLIE.toIsometryEquiv 0 = 0 from map_zero (starRingEnd ℂ)] at he

theorem centered_turn (h : Symmetric n 0 P) (hn : 0 < n)
    {x : Circle} (hx : (x:ℂ) ∈ crown n 1) : turn x P = P := by
  simpa only [turn,sub_zero,zero_add] using h.turn hn hx

structure Views (D : Dissection n k) (c : ℂ) (w : ℝ) extends Configuration D c w where
  tile : Set ℂ
  ref : ∃ i, (1:ℂ) ∈ D.part i ∧ tile = block D c w i
  angle : Fin k → Circle
  rev : Fin k → Bool
  pose : ∀ i, block D c w i = turn (angle i) (hand (rev i) tile)

theorem Configuration.views (H : Configuration D c w) : Nonempty (Views D c w) := by
  obtain ⟨o,ho⟩ := D.covered (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  choose u b hg using fun i => iso_form (D.rel o i)
  refine ⟨H, block D c w o,⟨o,ho,rfl⟩,u,b,?_⟩
  intro i
  let f (x : ℂ) := u i * (if b i then conj x else x)
  have hf (x) : D.rel o i (D.f o c + (w:ℂ)*x) = D.f i c + (w:ℂ)*f x := by
    have hc : D.rel o i (D.f o c) = D.f i c := by simp [Dissection.rel]
    rw [← hc,hg,hg i (D.f o c)]
    dsimp only [f]
    cases b i <;> simp <;> ring
  have hmem (x) : f x ∈ block D c w i ↔ x ∈ block D c w o := by
    change (D.f i c + (w:ℂ)*f x ∈ D.part i) ↔ _
    rw [← hf,← D.rel_part o i]
    exact (D.rel o i).injective.mem_set_image
  have honto : Function.Surjective f := by
    intro x
    have hu := Circle.coe_ne_zero (u i)
    dsimp only [f]
    cases b i
    · exact ⟨x/u i,mul_div_cancel₀ _ hu⟩
    · exact ⟨conj (x/u i),by simp [mul_div_cancel₀ _ hu]⟩
  have he : block D c w i = f '' block D c w o := by
    refine Subset.antisymm ?_ (image_subset_iff.mpr (fun x hx => (hmem x).mpr hx))
    intro z hz
    obtain ⟨x,rfl⟩ := honto z
    exact ⟨x,(hmem x).mp hz,rfl⟩
  rw [he]
  dsimp only [f,hand,turn,Hepta.flip]
  cases b i <;> simp [image_image]

namespace Views
variable (V : Views D c w)

theorem block_hull (i : Fin k) :
    convexHull ℝ (block D c w i) = frame n (V.angle i) := by
  obtain ⟨o,ho,he⟩ := V.ref
  have ha : convexHull ℝ V.tile = frame n 1 := by
    rw [he,block,view_hull V.pos,(V.corner (show (1:ℂ) ∈ crown n 1 from rfl) ho).hull,
      view_frame V.pos]
  rw [V.pose i]
  change convexHull ℝ ((rotation (V.angle i)).toIsometryEquiv '' hand (V.rev i) V.tile) = _
  rw [← iso_hull,hand_hull,ha]
  have him : hand (V.rev i) (frame n 1) = frame n 1 := by
    cases V.rev i
    · rfl
    exact flip_frame n
  rw [him]
  exact turn_frame _ _

theorem block_sub (i : Fin k) : block D c w i ⊆ frame n (V.angle i) := by
  rw [← V.block_hull]
  exact subset_convexHull _ _

theorem tile_region : Region V.tile := by
  obtain ⟨o,_,he⟩ := V.ref
  rw [he]
  exact view_region V.pos (D.region _) _

theorem tile_symmetric : Symmetric n 0 V.tile := by
  obtain ⟨o,_,he⟩ := V.ref
  rw [he]
  exact view_symmetric V.pos (V.toConfiguration.part o)

theorem aligned {i : Fin k} (ha : (V.angle i:ℂ) ∈ crown n 1) :
    block D c w i = hand (V.rev i) V.tile := by
  rw [V.pose]
  exact centered_turn (hand_symmetric _ V.tile_symmetric) (lt_of_lt_of_le (by decide) V.sides) ha

end Views
end Poly.Rotation
