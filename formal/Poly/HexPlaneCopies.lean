module

public import Poly.HexPlaneTransfer
public import Poly.HexPlaneMargins

@[expose] public section

/-! Rigid transport preserves the incidence pattern of the three axes
and the row score of every tile on a two-arrow path. -/

noncomputable section
namespace Poly.HexArrows
open HexStrip Set
open Hepta hiding edge

variable {k r p q : ℕ}
abbrev Faces (k r : ℕ) := Fin k × Fin r

variable {T : Paving (2*3) (Faces k r)} {A : T.Axes}

structure Copies (T : Paving (2*3) (Faces k r)) : Prop where
  move : ∀ a b : Fin k, ∃ g : ℂ ≃ₗᵢ[ℝ] ℂ,
    (∀ l, g (T.u (a,l)) = T.u (b,l)) ∧
    (∀ l, g (T.v (a,l)) = T.v (b,l)) ∧
    (∀ l m, g (T.p (a,l) - T.p (a,m)) = T.p (b,l) - T.p (b,m))

theorem positive (T : Paving (2*3) (Faces k r)) : 0 < k ∧ 0 < r := by
  obtain ⟨⟨a,b⟩,_⟩ := mem_iUnion.mp (T.cover.symm ▸ sec_origin_mem (by decide : 3 ≤ 2*3) :
    0 ∈ ⋃ t, T.tile t)
  exact ⟨Nat.zero_lt_of_lt a.isLt,Nat.zero_lt_of_lt b.isLt⟩

private theorem two_axes {a b c d : Axis} (h : a ≠ b) (h' : c ≠ d) :
    ∃ g : Equiv.Perm Axis, g a = c ∧ g b = d := by
  let f := Equiv.swap a c
  have ha : f a = c := Equiv.swap_apply_left ..
  have hb : c ≠ f b := by rw [← ha]; exact f.injective.ne h
  exact ⟨f.trans (Equiv.swap (f b) d),
    by rw [Equiv.trans_apply,ha,Equiv.swap_apply_of_ne_of_ne hb h'],Equiv.swap_apply_left ..⟩

private theorem parallel_image (g : ℂ ≃ₗᵢ[ℝ] ℂ) {d : ℂ} (hd : d ≠ 0) (w : ℂ) :
    height (g d) (g w) = 0 ↔ height d w = 0 := by
  have h : g d ≠ 0 := mt g.map_eq_zero_iff.mp hd
  conv_lhs => rw [← map_zero (height (g d)),height_eq h]
  conv_rhs => rw [← map_zero (height d),height_eq hd]
  simp only [zero_add,← map_smul,g.injective.eq_iff]

namespace Copies
variable (C : Copies T)
include C

theorem permutes (A : T.Axes) (a b : Fin k) :
    ∃ f : Equiv.Perm Axis, ∀ l : Fin r,
      A.U (b,l) = f (A.U (a,l)) ∧ A.V (b,l) = f (A.V (a,l)) := by
  let j : Fin r := ⟨0,(positive T).2⟩
  obtain ⟨f,hU,hV⟩ := two_axes (A.distinct (a,j)) (A.distinct (b,j))
  obtain ⟨g,hu,hv,_⟩ := C.move a b
  have eq (i i' : Axis) (h₁ : i' = A.U (b,j) ↔ i = A.U (a,j))
      (h₂ : i' = A.V (b,j) ↔ i = A.V (a,j)) : i' = f i := by
    have h₃ (x : Axis) : i' = f x ↔ f.symm i' = x := by
      exact ⟨fun he => by rw [he,f.symm_apply_apply],fun he => by rw [← he,f.apply_symm_apply]⟩
    rw [h₃]
    rw [← hU,h₃] at h₁
    rw [← hV,h₃] at h₂
    exact (show ∀ w x y z : Axis, w ≠ x → (y = w ↔ z = w) → (y = x ↔ z = x) → y = z
      by decide) _ _ _ _ (A.distinct (a,j)) h₁ h₂
  have h₁ (w : ℂ) : height (edge (A.U (b,j))) (g w) = 0 ↔
      height (edge (A.U (a,j))) w = 0 := by
    have h := parallel_image g (T.hu (a,j)) w
    rw [hu,A.u_eq,A.u_eq,height_scale_axis,height_scale_axis,div_eq_zero_iff,
      div_eq_zero_iff,or_iff_left (A.ha _),or_iff_left (A.ha _)] at h
    exact h
  have h₂ (w : ℂ) : height (edge (A.V (b,j))) (g w) = 0 ↔
      height (edge (A.V (a,j))) w = 0 := by
    have vn : T.v (a,j) ≠ 0 := by intro h; exact T.hv _ (by rw [h,map_zero])
    have h := parallel_image g vn w
    rw [hv,A.v_eq,A.v_eq,height_scale_axis,height_scale_axis,div_eq_zero_iff,
      div_eq_zero_iff,or_iff_left (A.hb _),or_iff_left (A.hb _)] at h
    exact h
  refine ⟨f,fun l => ⟨eq _ _ ?_ ?_,eq _ _ ?_ ?_⟩⟩
  · simpa only [hu,A.height_u le_rfl,eq_comm] using h₁ (T.u (a,l))
  · simpa only [hu,A.height_u le_rfl,eq_comm] using h₂ (T.u (a,l))
  · simpa only [hv,A.height_v le_rfl,eq_comm] using h₁ (T.v (a,l))
  · simpa only [hv,A.height_v le_rfl,eq_comm] using h₂ (T.v (a,l))

open Classical in
/-- Count a boundary contact only when the starting axis of the tile
is also the ending axis of a tile in this same group. -/
def reward (A : T.Axes) (t : Faces k r) : ℕ :=
  if ∃ m : Fin r, A.V (t.1,m) = A.U t then score A t else 0

theorem reward_equal (H : Grid A p q) (a b : Fin k) (l : Fin r) :
    reward A (a,l) = reward A (b,l) := by
  obtain ⟨f,hf⟩ := C.permutes A a b
  have h (m) : A.V (b,m) = A.U (b,l) ↔ A.V (a,m) = A.U (a,l) := by
    rw [(hf m).2,(hf l).1,f.injective.eq_iff]
  unfold reward
  simp only [h]
  split
  · rename_i he
    obtain ⟨m,hm⟩ := he
    obtain ⟨g,hu,_,hd⟩ := C.move a b
    have hi := H.transfer hm ((h m).mpr hm) g (hd l m) (hu l) (hu m)
    have h0 := hi 0 (.inl rfl)
    have h1 := hi 1 (.inr rfl)
    simp only [zero_mul,add_zero] at h0
    simp only [one_mul] at h1
    unfold score mark
    congr 1 <;> split_ifs <;> tauto
  · rfl

theorem reward_dvd (H : Grid A p q) : k ∣ ∑ t, reward A t := by
  let a : Fin k := ⟨0,(positive T).1⟩
  refine ⟨∑ l, reward A (a,l),?_⟩
  rw [Fintype.sum_prod_type]
  have e (b : Fin k) : ∑ l, reward A (b,l) = ∑ l, reward A (a,l) :=
    Finset.sum_congr rfl fun l _ => C.reward_equal H b a l
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

end Copies
end Poly.HexArrows
