module

public import Poly.SmallTrianglePath

@[expose] public section

/-! For the particular five- and ten-piece constructions, each closed
piece has exactly two connected components. They lie in opposite open
half-planes in the coordinates of the prototype. This is a statement
about these witnesses only. -/

noncomputable section
namespace Poly.SmallTriangle
open Set Hepta TriChamber Boards Complex

/-- The two nonempty path-connected sets are all the connected components. -/
def TwoComponents (P : Set ℂ) : Prop :=
  ∃ U V : Set ℂ, P = U ∪ V ∧ Disjoint U V ∧ IsPathConnected U ∧ IsPathConnected V ∧
    (∀ z ∈ U, connectedComponentIn P z = U) ∧ (∀ z ∈ V, connectedComponentIn P z = V)

def Separated (P : Set ℂ) : Prop :=
  ∃ U V : Set ℂ, P = U ∪ V ∧ IsPathConnected U ∧ IsPathConnected V ∧
    (∀ z ∈ U, 0 < z.re) ∧ (∀ z ∈ V, z.re < 0)

theorem Separated.two {P : Set ℂ} (h : Separated P) : TwoComponents P := by
  obtain ⟨U,V,hP,hU,hV,hu,hv⟩ := h
  have hc (x : ℂ) : IsPreconnected (connectedComponentIn P x) := isPreconnected_connectedComponentIn
  have he (x : ℂ) : connectedComponentIn P x ⊆ U ∨ connectedComponentIn P x ⊆ V := by
    let C := connectedComponentIn P x
    have hs (z : ℂ) (hz : z ∈ C) : z ∈ U ∨ z ∈ V := by
      rw [← Set.mem_union, ← hP]
      exact connectedComponentIn_subset _ _ hz
    by_cases ha : C ⊆ U
    · exact Or.inl ha
    obtain ⟨a,ha,na⟩ := not_subset.mp ha
    have hna := hv a ((hs a ha).resolve_left na)
    right
    intro b hb
    apply (hs b hb).resolve_left
    intro hbu
    obtain ⟨z,hz,h0⟩ := (hc x).intermediate_value ha hb continuous_re.continuousOn
      (show (0:ℝ) ∈ Icc a.re b.re from ⟨hna.le,(hu b hbu).le⟩)
    exact (hs z hz).elim (fun a => (hu z a).ne h0.symm) (fun a => (hv z a).ne h0)
  have hd : Disjoint U V := disjoint_left.mpr fun z hz hw => (hu z hz).asymm (hv z hw)
  refine ⟨U,V,hP,hd,hU,hV,?_,?_⟩
  · intro z hz
    have hs := hU.isConnected.isPreconnected.subset_connectedComponentIn hz
      (show U ⊆ P by rw [hP]; exact subset_union_left)
    exact Subset.antisymm ((he z).resolve_right fun e => disjoint_left.mp hd hz (e (hs hz))) hs
  · intro z hz
    have hs := hV.isConnected.isPreconnected.subset_connectedComponentIn hz
      (show V ⊆ P by rw [hP]; exact subset_union_right)
    exact Subset.antisymm ((he z).resolve_left fun e => disjoint_left.mp hd (e (hs hz)) hz) hs

theorem Separated.shrink {P : Set ℂ} (h : Separated P) {m : ℕ} (hm : 0 < m) :
    Separated (TriGrid.shrink m P) := by
  obtain ⟨U,V,rfl,hU,hV,hu,hv⟩ := h
  refine ⟨TriGrid.shrink m U,TriGrid.shrink m V, image_union _ _ _,
    hU.image (continuous_const.mul continuous_id),hV.image (continuous_const.mul continuous_id),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    simp only [inv_mul_eq_div, div_natCast_re]
    exact div_pos (hu _ hz) (by positivity)
  · rintro _ ⟨z,hz,rfl⟩
    simp only [inv_mul_eq_div, div_natCast_re]
    exact div_neg_of_neg_of_pos (hv _ hz) (by positivity)

theorem Realizes.two_square {N k t h : ℕ} {P : Set ℂ} (hr : Realizes N k t P)
    (hp : Separated P) (hh : 0 < h) :
    ∃ D : Dissection 3 (k*h^2), TwoComponents D.P := by
  obtain ⟨D,_,he,_⟩ := hr
  obtain ⟨E,hE⟩ := triangle_refine_square hh D
  refine ⟨E,?_⟩
  rw [hE,he]
  exact (hp.shrink hh).two

namespace Garkavy

local notation "ω" => root 3

private theorem re_third : (ω).re = -1/2 ∧ (ω^2).re = -1/2 := by
  have h := congrArg re TriChamber.center
  rw [add_re, add_re, one_re, zero_re, ← conjugate, conj_re] at h
  rw [← conjugate, conj_re]
  constructor <;> linarith

private theorem bounds {z : ℂ} (hz : z ∈ frame 3 1) : -1/2 ≤ z.re ∧ z.re ≤ 1 := by
  rw [TriGrid.frame_three (show (1:ℂ) ∈ crown 3 1 from rfl), one_mul, one_mul] at hz
  obtain ⟨h₁,h₂⟩ := re_third
  refine convexHull_min (t := {w : ℂ | -1/2 ≤ w.re} ∩ {w : ℂ | w.re ≤ 1}) ?_
    ((convex_halfSpace_ge reLm.isLinear _).inter (convex_halfSpace_le reLm.isLinear _)) hz
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl <;> norm_num [h₁,h₂]

private def level (q : Key) : ℤ := 2 * last 5 q - q.x - q.y

private theorem re_level (q : Key) : 2 * (weight 5 q).re = (level q : ℝ) := by
  obtain ⟨h₁,h₂⟩ := re_third
  simp [weight,level,h₁,h₂]
  ring

private theorem re_tile (a : Label) (z : ℂ) (hz : z ∈ tile 5 a) :
    (level a.1 = 2 → a.1.upper = false → 0 < z.re) ∧ (level a.1 < -2 → z.re < 0) := by
  obtain ⟨w,hw,rfl⟩ := hz
  have h := bounds ((Fundamental.full_tiling (by decide : 3 ≤ 3)).sub a.2 hw)
  have hl := re_level a.1
  rw [place, inv_mul_eq_div, div_natCast_re, add_re]
  constructor
  · intro hq he
    rw [hq] at hl
    norm_num [he] at hl ⊢
    linarith [h.1]
  · intro hq
    have hh : (level a.1 : ℝ) < -2 := by exact_mod_cast hq
    cases he : a.1.upper <;> norm_num [he] <;> linarith [h.1,h.2]

private def A : Key := ⟨false,1,1⟩
private def B : Key := ⟨false,3,1⟩
private def C : Key := ⟨true,2,1⟩
private def pin : Set ℂ := ⋃ i : Fin 3, tile 5 (A,false,i)
private def full (q : Key) : Set ℂ := ⋃ p : Pose, tile 5 (q,p)
private def rhomb : Set ℂ := full B ∪ full C
private abbrev P := patrakeevGarkavy
private abbrev R := P.pair.iso 5

private def code : Fin 3 ⊕ (Pose ⊕ Pose) → Label
  | .inl i => (A,false,i)
  | .inr (.inl p) => (B,p)
  | .inr (.inr p) => (C,p)

private theorem half : P.half 5 = pin ∪ rhomb := by
  have h₁ : ∀ j, ∃ i, P.part j = code i := by decide +kernel
  have h₂ : ∀ i, ∃ j, P.part j = code i := by decide +kernel
  have he : P.half 5 = ⋃ i, tile 5 (code i) := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro j
      obtain ⟨i,hi⟩ := h₁ j
      rw [hi]
      exact subset_iUnion (fun i => tile 5 (code i)) i
    · apply iUnion_subset
      intro i
      obtain ⟨j,hj⟩ := h₂ i
      rw [← hj]
      exact subset_iUnion (fun j => tile 5 (P.part j)) j
  rw [he, iUnion_sum, iUnion_sum]
  rfl

private theorem grouped_path {I : Type} [Nonempty I] (q : Key) (p : I → Pose) :
    IsPathConnected (⋃ i, tile 5 (q,p i)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨place 5 q 0, mem_iUnion.mpr ⟨i,joint _⟩,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  have hc := tile_cell (by decide : 0 < 5) (q,p j)
  have hp := hc.body.convex.isPathConnected (hc.thick.mono interior_subset)
  exact (hp.joinedIn _ (joint _) z hj).mono (subset_iUnion (fun j => tile 5 (q,p j)) j)

private theorem pin_path : IsPathConnected pin := grouped_path A (fun i => (false,i))

private theorem rhomb_path : IsPathConnected rhomb := by
  refine (grouped_path B id).union (grouped_path C id)
    ⟨_,mem_iUnion.mpr ⟨(false,2),tip _⟩,mem_iUnion.mpr ⟨(false,0),?_⟩⟩
  have he : place 5 B (ω^2) = place 5 C (ω^0) := by
    norm_num [B,C,place,weight,last]
    linear_combination TriChamber.center
  change place 5 B (ω^2) ∈ tile 5 (C,false,0)
  rw [he]
  exact tip _

private theorem first_link : (rhomb ∩ R '' pin).Nonempty := by
  rw [pin,image_iUnion]
  refine ⟨_,Or.inl (mem_iUnion.mpr ⟨(false,2),tip _⟩),mem_iUnion.mpr ⟨1,?_⟩⟩
  rw [Rigid.image]
  have he : place 5 B (ω^2) = place 5 ⟨false,2,2⟩ (ω^1) := by
    norm_num [B,place,weight,last]
    ring
  change place 5 B (ω^2) ∈ _
  rw [he]
  exact tip (P.pair.act 5 (A,false,1))

private theorem second_link : (rhomb ∩ R '' rhomb).Nonempty := by
  rw [rhomb,image_union, full, image_iUnion]
  refine ⟨_,Or.inl (mem_iUnion.mpr ⟨(false,1),tip _⟩),
    Or.inl (mem_iUnion.mpr ⟨(false,0),?_⟩)⟩
  rw [Rigid.image]
  have he : place 5 B (ω^1) = place 5 ⟨false,4,0⟩ (ω^2) := by
    norm_num [B,place,weight,last]
    ring
  change place 5 B (ω^1) ∈ _
  rw [he]
  exact tip (P.pair.act 5 (B,false,0))

private theorem pin_pos (z : ℂ) (hz : z ∈ pin) : 0 < z.re := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact (re_tile (A,false,i) z hi).1 (show level A = 2 by decide) rfl

private theorem rhomb_neg (z : ℂ) (hz : z ∈ rhomb) : z.re < 0 := by
  rcases hz with h|h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (re_tile (B,i) z hi).2 (show level B < -2 by decide)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (re_tile (C,i) z hi).2 (show level C < -2 by decide)

private theorem mate_neg (z : ℂ) (hz : z ∈ R '' P.half 5) : z.re < 0 := by
  rw [Pattern.half,image_iUnion] at hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  rw [Rigid.image] at hj
  have he : ∀ i, level (P.pair.act 5 (P.part i)).1 < -2 := by decide +kernel
  exact (re_tile _ z hj).2 (he j)

theorem half_separated : Separated (patrakeevGarkavy.half 5) :=
  ⟨pin,rhomb,half,pin_path,rhomb_path,pin_pos,rhomb_neg⟩

theorem whole_separated : Separated (patrakeevGarkavy.whole 5) := by
  refine ⟨pin,rhomb ∪ R '' P.half 5,?_,pin_path,?_,pin_pos,?_⟩
  · rw [Pattern.whole_eq,half,union_assoc]
  · rw [half,image_union,← union_assoc]
    obtain ⟨z,hz,hw⟩ := second_link
    exact (rhomb_path.union (pin_path.image R.continuous) first_link).union
      (rhomb_path.image R.continuous) ⟨z,Or.inl hz,hw⟩
  · exact fun z h => h.elim (rhomb_neg z) (mate_neg z)

end Garkavy
end Poly.SmallTriangle
