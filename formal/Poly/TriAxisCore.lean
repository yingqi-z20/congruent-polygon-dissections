module

public import Poly.TriAxisCount
public import Poly.TriAxisWidth
public import Poly.TriAxisMultiplicity

@[expose] public section

/-! At any fixed starting height, the upward copies form a region with
that lower supporting line. Its horizontal length jump counts those
copies, and is bounded by the available width. -/
noncomputable section
namespace Poly.TriAxis
open Set Hepta

variable {k : ℕ}

namespace Raised
variable (w : Raised k)

private theorem base_width {x : ℝ} {i : Fin k} (hi : i ∈ w.group false x) :
    (J (w.part i)).coeff x = (J w.P).coeff 0 := by
  obtain ⟨hy,hs⟩ := w.mem_group.mp hi
  simp [start,hy] at hs
  rw [Board.part,Pose.J_image _ w.shape,coeff_Y_mul,hy,hs,sub_self]
  rfl

theorem width (x : ℝ) (_hx : 0 ≤ x) (hx' : x ≤ w.d) :
    (w.slots false).coeff x ≤ (w.slots false).coeff 0 * (1-x) := by
  let G := w.group false x
  let A := fun i : G => w.part i
  have ha (i : G) : Region (A i) := w.region _
  have ht : Tiling (⋃ i, A i) A :=
    ⟨rfl,fun _ _ h => w.tile.apart (fun e => h (Subtype.ext e))⟩
  have hs : (⋃ i, A i) ⊆ T := iUnion_subset fun i => w.sub i
  have hl : ∀ z ∈ ⋃ i, A i, x ≤ z.im := by
    intro z hz
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨hy,he⟩ := w.mem_group.mp i.property
    rw [w.forward hy,he]
    exact le_add_of_nonneg_right (w.heights u hu).1
  have hh := width_bound (region_iUnion ha) hs hl (by unfold d at hx'; linarith [w.height_pos])
  have he (i : G) : (J (A i)).coeff x = (J w.P).coeff 0 := w.base_width i.property
  rw [← J_sum ht ha,coeff_sum] at hh
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hh
  rw [w.slots_coeff false x]
  calc
    _ = (w.slots false).coeff 0 * ((G.card : ℝ) * (J w.P).coeff 0) := by
      rw [mul_left_comm,w.base_total,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh w.base_pos.le

def data : Data k where
  A := w.slots false
  B := w.slots true
  J := J w.P
  U := U w.P
  H := w.H
  d := w.d
  c := (w.slots false).coeff 0
  s := (w.slots false).coeff w.d
  height := sub_add_cancel ..
  positive := w.height_pos
  rangeA := w.slots_range false
  rangeB := w.slots_range true
  intA := fun x => ⟨_,w.slots_coeff false x⟩
  intB := fun x => ⟨_,w.slots_coeff true x⟩
  base := rfl
  apex := rfl
  no_apex := w.no_apex
  base_pos := w.base_pos
  apex_pos := w.apex_pos
  apex_bound := w.apex_bound
  width := w.width
  count := w.count
  horizontal := w.horizontal
  oblique := w.oblique

end Raised

theorem Board.classify (w : Board k) : ∃ h : ℕ, 0 < h ∧ (k = h^2 ∨ k = 2*h^2) := by
  obtain ⟨r,_⟩ := w.normalize
  exact r.data.classify

theorem Board.square (w : Board k) (hd : w.direct) : ∃ h : ℕ, 0 < h ∧ k = h^2 := by
  obtain ⟨r,hr⟩ := w.normalize
  exact r.data.square (r.apex_unique (hr hd))

end Poly.TriAxis
