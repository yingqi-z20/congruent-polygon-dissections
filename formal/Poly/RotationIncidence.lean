module

public import Poly.RotationCentral

@[expose] public section

/-! Count incidences from a piece's point of view. A piece off the
centre can have isolated contacts with at most two outer sides. The
aligned pieces are counted once each, using only the left endpoint
and the interior of each side. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex
open scoped ComplexConjugate Classical

variable {n k : ℕ} {D : Dissection n k} {c a b z : ℂ} {w : ℝ}
  {i : Fin k}

def vertex (j : Fin n) := root n ^ j.val

theorem vertex_mem (hn : 0 < n) (j : Fin n) : vertex j ∈ crown n 1 :=
  sec_vertex hn _

theorem vertex_inj (hn : 0 < n) : Function.Injective (vertex (n := n)) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact fun i j h => Fin.ext ((root_primitive hn).pow_inj i.isLt j.isLt h)

theorem height_rotate (_ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (z : ℂ) :
    height (dir n b) (b/a*z) = height (dir n a) z := by
  change (b/a*z/dir n b).im = (z/dir n a).im
  rw [dir_mul n b,dir_mul n a,show b/a*z=b*(z/a) by ring,mul_div_mul_left _ _ hb,
    div_mul_eq_div_div]

namespace Views
variable (V : Views D c w)

theorem touches_min (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hb : b ∈ crown n 1)
    (hi : i ∈ V.touches a) : height (dir n a) (D.f i c) ≤ height (dir n b) (D.f i c) := by
  obtain ⟨z,hz⟩ := V.mem_touches.mp hi
  have ha' := crown_ne ha (by omega) one_ne_zero
  have hb' := crown_ne hb (by omega) one_ne_zero
  have hm : b/a*z ∈ crown n (V.angle i) := by
    change (b/a*z)^n = (V.angle i:ℂ)^n
    rw [mul_pow,show (b/a)^n = 1^n from crown_div one_ne_zero hb ha,one_pow,one_mul]
    exact hz.vertex
  have hh := side_low hn one_ne_zero hb _
    (V.allowed i (subset_convexHull ℝ _ hm))
  have h₀ := height_rotate ha' hb' n a
  rw [div_mul_cancel₀ _ ha'] at h₀
  rw [h₀,← hz.level,map_add,map_add,mul_left_comm (w:ℂ) (b/a),
    height_rotate ha' hb'] at hh
  exact (add_le_add_iff_right _).mp hh

theorem touches_two (hn : 5 ≤ n) (hc : D.f i c ≠ 0) :
    (Finset.univ.filter (fun j : Fin n => i ∈ V.touches (vertex j))).card ≤ 2 := by
  have hn' : 0 < n := by omega
  let f (j : Fin n) := D.f i c / dir n (vertex j)
  apply bool_bound _ (fun j => decide (0 ≤ (f j).re))
  intro j hj l hl he
  have hj' := (Finset.mem_filter.mp hj).2
  have hl' := (Finset.mem_filter.mp hl).2
  have hjv := vertex_mem hn' j
  have hlv := vertex_mem hn' l
  have hh : (f j).im = (f l).im :=
    le_antisymm (V.touches_min hn hjv hlv hj') (V.touches_min hn hlv hjv hl')
  have heq : ‖f j‖ = ‖f l‖ := by
    simp only [f,norm_div,dir,norm_mul,crown_unit hn' norm_one hjv,crown_unit hn' norm_one hlv]
  have h : f j = f l := by
    rcases equal_im hh heq with h|h
    · exact h
    have hr : (f j).re = -(f l).re := by rw [h,neg_re,conj_re]
    have hsign : 0 ≤ (f j).re ↔ 0 ≤ (f l).re := by simpa using he
    apply Complex.ext _ hh
    by_cases h₁ : 0 ≤ (f j).re
    · linarith [hsign.mp h₁]
    linarith [mt hsign.mpr h₁]
  apply vertex_inj hn'
  unfold f at h
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  have hd := inv_injective (mul_left_cancel₀ hc h)
  rw [dir_mul n (vertex j),dir_mul n (vertex l)] at hd
  exact mul_right_cancel₀ (base_ne hn) hd

theorem center_side (hi : V.OnSide a i) :
    height (dir n a) (D.f i c) = (1-w) * height (dir n a) a := by
  have h := hi.2
  rw [← real_smul,map_add,map_smul,smul_eq_mul] at h
  linarith

private theorem on_vertex (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hb : b ∈ crown n 1)
    (he : height (dir n a) b = height (dir n a) a) : b = a ∨ b = a*root n := by
  by_contra! h
  exact (crown_high hn one_ne_zero ha hb h.1 h.2).ne he.symm

private theorem same_edge (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hb : b ∈ crown n 1)
    (h₁ : height (dir n b) a = height (dir n b) b)
    (h₂ : height (dir n b) (a*root n) = height (dir n b) b) : a = b := by
  rcases on_vertex hn hb ha h₁ with h | h
  · exact h
  rcases on_vertex hn hb (next_mem ha (by omega)) h₂ with g | g
  · have he : root n * root n = 1 := by
      apply mul_left_cancel₀ (crown_ne hb (by omega) one_ne_zero)
      rw [← mul_assoc,← h,g,mul_one]
    have hh := (bend_up hn one_ne_zero true).2
    change 0 < (adj n true (adj n true 1) / orient true 1).im at hh
    simp [adj,orient,he] at hh
  exact mul_right_cancel₀ (sec_root_ne n) g

theorem middle_unique (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hb : b ∈ crown n 1)
    (hm : i ∈ V.middle a) (hs : V.OnSide b i) : a=b := by
  have hr := V.middle_range hn ha hm
  have hi := V.mem_along.mp (Finset.mem_sdiff.mp hm).1
  let t := V.start a i
  have ht : D.f i c = (1-w-t) • a + t • (a*root n) := by
    have he := V.start_eq hn ha hi
    rw [line,real_smul,dir] at he
    dsimp only [t]
    rw [real_smul,real_smul,ofReal_sub,ofReal_sub,ofReal_one]
    linear_combination he
  have h₁ := side_low hn one_ne_zero hb _ (subset_convexHull ℝ _ ha)
  have h₂ := side_low hn one_ne_zero hb _ (subset_convexHull ℝ _ (next_mem ha (by omega)))
  have he := V.center_side hs
  rw [ht,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hp : 0 < 1-w-t := sub_pos.mpr hr.2
  have hq : 0 < t := hr.1
  apply same_edge hn ha hb
  · exact le_antisymm (le_of_not_gt fun h => by
      linarith [mul_lt_mul_of_pos_left h hp,mul_le_mul_of_nonneg_left h₂ hq.le]) h₁
  exact le_antisymm (le_of_not_gt fun h => by
    linarith [mul_lt_mul_of_pos_left h hq,mul_le_mul_of_nonneg_left h₁ hp.le]) h₂


def slots (a : ℂ) := owners D a ∪ V.middle a

theorem slots_along (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : i ∈ V.slots a) :
    V.OnSide a i := by
  rcases Finset.mem_union.mp hi with h|h
  · exact (V.on_left hn ha (mem_owners.mp h)).1
  exact V.mem_along.mp (Finset.mem_sdiff.mp h).1

theorem slots_four (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    4 ≤ (V.slots a).card := by
  have hd : Disjoint (owners D a) (V.middle a) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (mem_ends.mpr (.inl (mem_owners.mp hi)))
  rw [slots,Finset.card_union_of_disjoint hd,V.owners_card hn hk ha]
  have := V.middle_two hn hk ha
  omega

theorem slots_one (hn : 5 ≤ n) (hk : 3 ≤ k) (i : Fin k) :
    (Finset.univ.filter (fun j : Fin n => i ∈ V.slots (vertex j))).card ≤ 1 := by
  have hn' : 0 < n := by omega
  rw [Finset.card_le_one]
  intro j hj l hl
  apply vertex_inj hn'
  have h₁ := (Finset.mem_filter.mp hj).2
  have h₂ := (Finset.mem_filter.mp hl).2
  have hj' := vertex_mem hn' j
  have hl' := vertex_mem hn' l
  rcases Finset.mem_union.mp h₁ with h | h
  · rcases Finset.mem_union.mp h₂ with g | g
    · exact V.only_vertex (V.lt_one hk) hj' hl' (mem_owners.mp h) (mem_owners.mp g)
    exact (V.middle_unique hn hl' hj' g (V.slots_along hn hj' h₁)).symm
  exact V.middle_unique hn hj' hl' h (V.slots_along hn hl' h₂)

theorem slots_no_hit (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hb : b ∈ crown n 1)
    (hi : i ∈ V.slots a) (hj : i ∈ V.touches b) : False := by
  obtain ⟨_,hz⟩ := V.mem_touches.mp hj
  exact hz.off (V.contact_side hn hb (V.slots_along hn ha hi).1
    (subset_convexHull ℝ _ hz.vertex) hz.level)

end Views
end Poly.Rotation
