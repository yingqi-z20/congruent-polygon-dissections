module

public import Poly.HexStripWeights

@[expose] public section

/-! Projection to each pair of axes. We use finite corner sums, so no
regularity of the test functions and no edge-to-edge hypothesis is needed. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta Complex

variable {n : ℕ} {ι : Type*}

theorem polarity_reverse (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    polarity (height (edge j) (edge i)) = -polarity (height (edge i) (edge j)) := by
  unfold polarity
  rcases lt_or_gt_of_ne hij with h|h
  · rw [ite_eq_right (edge_height_neg hn h).not_gt,ite_eq_left (edge_height_pos hn h)]
  · rw [ite_eq_left (edge_height_pos hn h),ite_eq_right (edge_height_neg hn h).not_gt,neg_neg]

namespace Paving
variable (T : Paving (2*n) ι)

/-- Signed lengths in units of the outer side, together with the axis
of each of the two generating vectors. -/
structure Axes where
  U : ι → Fin n
  V : ι → Fin n
  a : ι → ℝ
  b : ι → ℝ
  ha : ∀ t, a t ≠ 0
  hb : ∀ t, b t ≠ 0
  u_eq : ∀ t, T.u t = a t • edge (U t)
  v_eq : ∀ t, T.v t = b t • edge (V t)

def axes [Fintype ι] (hn : 3 ≤ n) : T.Axes := by
  choose U hU using fun t => T.axis_exists hn t (Or.inl rfl)
  choose V hV using fun t => T.axis_exists hn t (Or.inr rfl)
  choose a ha hu using fun t => parallel_smul (edge_ne hn (U t)) (T.hu t) (hU t)
  have hv' (t) : T.v t ≠ 0 := by intro h; exact T.hv t (by rw [h,map_zero])
  choose b hb hv using fun t => parallel_smul (edge_ne hn (V t)) (hv' t) (hV t)
  exact ⟨U,V,a,b,ha,hb,hu,hv⟩

namespace Axes
variable {T} (A : T.Axes)

theorem distinct (t : ι) : A.U t ≠ A.V t := by
  intro h
  apply T.hv t
  rw [A.u_eq,A.v_eq,h,height_scale_axis,map_smul,height_self,smul_zero,zero_div]

theorem abs_a (hn : 3 ≤ n) (t : ι) : |A.a t| = ‖T.u t‖ / sideLength n := by
  rw [A.u_eq,norm_smul,Real.norm_eq_abs,edge_norm hn,mul_div_cancel_right₀ _ (sideLength_pos hn).ne']

theorem abs_b (hn : 3 ≤ n) (t : ι) : |A.b t| = ‖T.v t‖ / sideLength n := by
  rw [A.v_eq,norm_smul,Real.norm_eq_abs,edge_norm hn,mul_div_cancel_right₀ _ (sideLength_pos hn).ne']

theorem height_u (hn : 3 ≤ n) (i : Fin n) (t : ι) :
    height (edge i) (T.u t) = 0 ↔ i = A.U t := by
  rw [A.u_eq,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right (A.ha t),edge_height_eq hn]

theorem height_v (hn : 3 ≤ n) (i : Fin n) (t : ι) :
    height (edge i) (T.v t) = 0 ↔ i = A.V t := by
  rw [A.v_eq,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right (A.hb t),edge_height_eq hn]

theorem delta_u (hn : 3 ≤ n) (i : Fin n) (t : ι) :
    delta (edge i) (T.u t) = if i = A.U t then A.a t else 0 := by
  rw [A.u_eq,delta_smul,delta_edge hn,mul_ite,mul_one,mul_zero]

theorem delta_v (hn : 3 ≤ n) (i : Fin n) (t : ι) :
    delta (edge i) (T.v t) = if i = A.V t then A.b t else 0 := by
  rw [A.v_eq,delta_smul,delta_edge hn,mul_ite,mul_one,mul_zero]

theorem equal_u (hn : 3 ≤ n) {t t' : ι} (h : T.u t = T.u t') :
    A.U t = A.U t' ∧ A.a t = A.a t' := by
  have hi : A.U t = A.U t' := by rw [← A.height_u hn,← h,A.height_u hn]
  have e := congrArg (delta (edge (A.U t))) h
  rw [A.delta_u hn, A.delta_u hn, ite_eq_left rfl,ite_eq_left hi] at e
  exact ⟨hi,e⟩

variable [Fintype ι]

/-- Rectangular weight of a tile. It vanishes on projection to any
pair other than the tile's own pair of axes. -/
def rect (hn : 3 ≤ n) (i j : Fin n) (F G : ℝ → ℝ) (t : ι) : ℝ :=
  (if i = A.U t ∧ j = A.V t then
    inc F ((T.coord hn i).F (T.p t)) (A.a t) * inc G ((T.coord hn j).F (T.p t)) (A.b t)
    else 0) +
  (if i = A.V t ∧ j = A.U t then
    inc F ((T.coord hn i).F (T.p t)) (A.b t) * inc G ((T.coord hn j).F (T.p t)) (A.a t)
    else 0)

theorem flux_tile (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (F G : ℝ → ℝ) (t : ι) :
    flux (T.tile t) (edge i) (T.test hn i j F G) =
      -polarity (height (edge i) (edge j)) * A.rect hn i j F G t := by
  have hs : (if 0 < height (T.u t) (T.v t) then (1:ℝ) else -1) =
      polarity (height (edge (A.U t)) (edge (A.V t))) * polarity (A.a t) * polarity (A.b t) := by
    rw [A.u_eq,A.v_eq]
    exact polarity_height hn (A.distinct t) (A.ha t) (A.hb t)
  rw [tile,flux_para (T.hu t) (T.hv t) (edge_ne hn i),hs]
  simp only [A.height_u hn,A.height_v hn,test,Coord.both,Coord.fst,Coord.snd,
    A.delta_u hn,A.delta_v hn,rect]
  by_cases h1 : i = A.U t
  · have h2 : i ≠ A.V t := h1 ▸ A.distinct t
    have h3 : j ≠ A.U t := h1 ▸ hij.symm
    by_cases h4 : j = A.V t
    · subst i; subst j
      simp only [A.distinct t,(A.distinct t).symm,↓reduceIte, true_or, true_and, false_and,
        add_zero,inc]
      ring
    · simp only [h1,A.distinct t,h3,h4,↓reduceIte,true_or,true_and,false_and,add_zero]
      ring
  by_cases h2 : i = A.V t
  · have h4 : j ≠ A.V t := h2 ▸ hij.symm
    by_cases h3 : j = A.U t
    · subst i; subst j
      rw [polarity_reverse hn (A.distinct t)]
      simp only [A.distinct t,(A.distinct t).symm,↓reduceIte, false_or, true_and, false_and,
        zero_add,add_zero,inc]
      ring
    · simp only [h2,(A.distinct t).symm,h3,h4,↓reduceIte,false_or,true_and,false_and,
        add_zero]
      ring
  simp [h1,h2]

/-- Projected tiles have the same total weight as the unit square, for all
real functions on the two coordinate axes, including step functions. -/
theorem sum_rect (hn : 3 ≤ n) (i j : Fin n) (F G : ℝ → ℝ) :
    ∑ t, A.rect hn i j F G t = if i = j then 0 else (F 1 - F 0) * (G 1 - G 0) := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro t _
    have h1 : ¬ (i = A.U t ∧ i = A.V t) := fun h => A.distinct t (h.1.symm.trans h.2)
    have h2 : ¬ (i = A.V t ∧ i = A.U t) := fun h => A.distinct t (h.2.symm.trans h.1)
    rw [rect,ite_eq_right h1,ite_eq_right h2,zero_add]
  rw [ite_eq_right hij]
  have h := T.sum_flux (edge_ne hn i) (T.test hn i j F G)
  simp only [A.flux_tile hn hij,T.flux_outer hn hij,← Finset.mul_sum] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (polarity_ne _)) h

/-- A one-coordinate weight after summing over the second direction. -/
def slice (hn : 3 ≤ n) (i : Fin n) (F : ℝ → ℝ) (t : ι) : ℝ :=
  (if i = A.U t then inc F ((T.coord hn i).F (T.p t)) (A.a t) * |A.b t| else 0) +
  (if i = A.V t then inc F ((T.coord hn i).F (T.p t)) (A.b t) * |A.a t| else 0)

theorem sum_slice (hn : 3 ≤ n) (i : Fin n) (F : ℝ → ℝ) :
    ∑ t, A.slice hn i F t = ((n:ℝ) - 1) * (F 1 - F 0) := by
  have h (t : ι) : ∑ j, A.rect hn i j F id t = A.slice hn i F t := by
    simp [rect,slice,ite_and,Finset.sum_add_distrib,Finset.sum_ite_irrel]
  have e (j : Fin n) : (if i = j then 0 else (F 1 - F 0) * (id 1 - id 0)) =
      (F 1 - F 0) - (if i = j then F 1 - F 0 else 0) := by
    split <;> simp
  simp_rw [← h]
  rw [Finset.sum_comm]
  simp_rw [A.sum_rect hn,e]
  simp [Finset.sum_sub_distrib,nsmul_eq_mul]
  ring

/-- Area in all pairs of directions, normalized by the outer side length.
The factor of two from ordered pairs cancels on both sides. -/
theorem area (hn : 3 ≤ n) : ∑ t, |A.a t| * |A.b t| = (n.choose 2 : ℝ) := by
  have h (t : ι) : ∑ i, A.slice hn i id t = 2 * (|A.a t| * |A.b t|) := by
    simp [slice,Finset.sum_add_distrib]
    ring
  have e : (2:ℝ) * n.choose 2 = n * ((n:ℝ) - 1) := by
    have ec := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_choose_two n)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at ec
    norm_num at ec
    exact ec
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [Finset.mul_sum,e]
  simp_rw [← h]
  rw [Finset.sum_comm]
  simp [A.sum_slice hn,nsmul_eq_mul,mul_sub]

end Axes
end Paving
end Poly.HexStrip
