module

public import Poly.Basic

@[expose] public section

/-! Axis-aligned rectangular dissections and the common-side obstruction.

Arbitrary functions F,G weight a rectangle by the product of differences
of their endpoint values. This weight is additive for any finite rectangular
tiling, including T-junctions. We prove this by taking one-dimensional jumps
at endpoints twice. The choices F = G = id and F = G = fract(· / b) give
area and side integrality without any regularity assumptions on F or G.
-/

noncomputable section
namespace Poly.HexStrip
open Filter Set Topology

private theorem left_test (t a : ℝ) :
    ∀ᶠ x in 𝓝[<] t, x ≠ a ∧ (a < x ↔ a < t) ∧ (x < a ↔ t ≤ a) := by
  rcases lt_or_ge a t with h | h
  · filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with x hx
    exact ⟨hx.ne', iff_of_true hx h, iff_of_false hx.not_gt h.not_ge⟩
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    have he := (show x < t from hx).trans_le h
    exact ⟨he.ne, iff_of_false he.not_gt h.not_gt, iff_of_true he h⟩

private theorem right_test (t a : ℝ) :
    ∀ᶠ x in 𝓝[>] t, x ≠ a ∧ (a < x ↔ a ≤ t) ∧ (x < a ↔ t < a) := by
  rcases lt_or_ge t a with h | h
  · filter_upwards [(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with x hx
    exact ⟨hx.ne, iff_of_false hx.not_gt h.not_ge, iff_of_true hx h⟩
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    have he := h.trans_lt (show t < x from hx)
    exact ⟨he.ne', iff_of_true he h, iff_of_false he.not_gt h.not_gt⟩

private theorem jump_at {a b : ℝ} (hab : a < b) (t w : ℝ) :
    (if a < t ∧ t ≤ b then w else 0) - (if a ≤ t ∧ t < b then w else 0) =
    (if t = b then w else 0) - (if t = a then w else 0) := by
  rcases lt_trichotomy t a with h | rfl | h
  · simp [h.not_gt,h.not_ge,h.ne,(h.trans hab).ne]
  · simp [hab, hab.ne]
  · rcases lt_trichotomy t b with h' | rfl | h'
    · simp [h,h.le,h.ne',h',h'.le,h'.ne]
    · simp [h,h.ne']
    · simp [h'.not_ge,h'.not_gt,h.ne',h'.ne']

variable {ι : Type*} [Fintype ι]

/-- Equality of weighted interval multiplicities off the finitely many
endpoints implies equality after replacing length by any endpoint difference. -/
theorem interval_weights {a b w : ι → ℝ} {A B W : ℝ}
    (hab : ∀ i, a i < b i) (hAB : A < B)
    (hm : ∀ x : ℝ, x ≠ A → x ≠ B → (∀ i, x ≠ a i ∧ x ≠ b i) →
      (∑ i, if a i < x ∧ x < b i then w i else 0) =
      if A < x ∧ x < B then W else 0) (F : ℝ → ℝ) :
    (∑ i, (F (b i) - F (a i)) * w i) = (F B - F A) * W := by
  classical
  have jump (t : ℝ) :
      (∑ i, ((if t = b i then w i else 0) - (if t = a i then w i else 0))) =
      (if t = B then W else 0) - (if t = A then W else 0) := by
    have hl : (∑ i, if a i < t ∧ t ≤ b i then w i else 0) =
        if A < t ∧ t ≤ B then W else 0 := by
      obtain ⟨x,hxA,hxB,hx⟩ := ((left_test t A).and ((left_test t B).and
        (eventually_all.mpr fun i => (left_test t (a i)).and (left_test t (b i))))).exists
      have e := hm x hxA.1 hxB.1 fun i => ⟨(hx i).1.1,(hx i).2.1⟩
      simp only [hxA.2.1,hxB.2.2] at e
      refine Eq.trans ?_ e
      apply Finset.sum_congr rfl
      intro i _
      simp only [(hx i).1.2.1,(hx i).2.2.2]
    have hr : (∑ i, if a i ≤ t ∧ t < b i then w i else 0) =
        if A ≤ t ∧ t < B then W else 0 := by
      obtain ⟨x,hxA,hxB,hx⟩ := ((right_test t A).and ((right_test t B).and
        (eventually_all.mpr fun i => (right_test t (a i)).and (right_test t (b i))))).exists
      have e := hm x hxA.1 hxB.1 fun i => ⟨(hx i).1.1,(hx i).2.1⟩
      simp only [hxA.2.1,hxB.2.2] at e
      refine Eq.trans ?_ e
      apply Finset.sum_congr rfl
      intro i _
      simp only [(hx i).1.2.1,(hx i).2.2.2]
    simp_rw [← jump_at (hab _) t, ← jump_at hAB t]
    rw [Finset.sum_sub_distrib,hl,hr]
  let K := insert A (insert B (Finset.univ.image a ∪ Finset.univ.image b))
  have aux {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (v : ℝ) :
      (∑ t ∈ K, F t * ((if t = y then v else 0) - (if t = x then v else 0))) =
        (F y - F x) * v := by
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', ite_eq_left hy, ite_eq_left hx, sub_mul]
  have total := Finset.sum_congr (s₁ := K) rfl fun t _ => congrArg (F t * ·) (jump t)
  simp only [Finset.mul_sum] at total
  rw [Finset.sum_comm, aux (by simp [K]) (by simp [K])] at total
  refine Eq.trans ?_ total
  apply Finset.sum_congr rfl
  intro i _
  exact (aux (by simp [K]) (by simp [K]) _).symm

/-- A finite axis-aligned tiling by closed nondegenerate rectangles. -/
structure RectangleTiling (ι : Type*) (S : ℝ) where
  a : ι → ℝ
  b : ι → ℝ
  c : ι → ℝ
  d : ι → ℝ
  horizontal : ∀ i, a i < b i
  vertical : ∀ i, c i < d i
  cover : (⋃ i, Icc (a i) (b i) ×ˢ Icc (c i) (d i)) = Icc 0 S ×ˢ Icc 0 S
  apart : Pairwise fun i j => Disjoint
    (interior (Icc (a i) (b i) ×ˢ Icc (c i) (d i)))
    (interior (Icc (a j) (b j) ×ˢ Icc (c j) (d j)))

namespace RectangleTiling
variable {S : ℝ} (T : RectangleTiling ι S)

private theorem point_count (x y : ℝ) (hx : x ≠ 0) (hx' : x ≠ S)
    (hy : y ≠ 0) (hy' : y ≠ S) (hxi : ∀ i, x ≠ T.a i ∧ x ≠ T.b i)
    (hyi : ∀ i, y ≠ T.c i ∧ y ≠ T.d i) :
    (∑ i, if T.a i < x ∧ x < T.b i then
      (if T.c i < y ∧ y < T.d i then (1:ℝ) else 0) else 0) =
    if 0 < x ∧ x < S then (if 0 < y ∧ y < S then 1 else 0) else 0 := by
  let H := fun i => (T.a i < x ∧ x < T.b i) ∧ (T.c i < y ∧ y < T.d i)
  have equivalence : (∃ i, H i) ↔ (0 < x ∧ x < S) ∧ (0 < y ∧ y < S) := by
    have e := Set.ext_iff.mp T.cover (x,y)
    simp only [mem_iUnion,mem_prod,mem_Icc] at e
    refine Iff.trans ?_ (e.trans ?_)
    · apply exists_congr
      intro i
      exact ⟨fun h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩,
        fun h => ⟨⟨h.1.1.lt_of_ne (hxi i).1.symm,h.1.2.lt_of_ne (hxi i).2⟩,
          h.2.1.lt_of_ne (hyi i).1.symm,h.2.2.lt_of_ne (hyi i).2⟩⟩
    · exact ⟨fun h => ⟨⟨h.1.1.lt_of_ne hx.symm,h.1.2.lt_of_ne hx'⟩,
          h.2.1.lt_of_ne hy.symm,h.2.2.lt_of_ne hy'⟩,
        fun h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩⟩
  simp only [← ite_and]
  by_cases h : ∃ i, H i
  · rw [ite_eq_left (equivalence.mp h)]
    obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left hi]
    intro j _ hji
    apply ite_eq_right
    intro hj
    have hd := T.apart hji
    simp only [interior_prod_eq, interior_Icc] at hd
    exact disjoint_left.mp hd (show (x,y) ∈ Ioo (T.a j) (T.b j) ×ˢ Ioo (T.c j) (T.d j) from hj) hi
  · rw [ite_eq_right (mt equivalence.mpr h)]
    exact Finset.sum_eq_zero (fun i _ => ite_eq_right fun hi => h ⟨i,hi⟩)

/-- Along any horizontal slice avoiding all horizontal sides, the endpoint
differences of an arbitrary function add up to that of the outer side. -/
theorem slice (hS : 0 < S) (F : ℝ → ℝ) (y : ℝ) (hy : y ≠ 0) (hy' : y ≠ S)
    (hyi : ∀ i, y ≠ T.c i ∧ y ≠ T.d i) :
    (∑ i, if T.c i < y ∧ y < T.d i then F (T.b i) - F (T.a i) else 0) =
      if 0 < y ∧ y < S then F S - F 0 else 0 := by
  have h := interval_weights
    (w := fun i => if T.c i < y ∧ y < T.d i then (1:ℝ) else 0)
    (W := if 0 < y ∧ y < S then 1 else 0)
    T.horizontal hS (fun x hx hx' hxi => T.point_count x y hx hx' hy hy' hxi hyi) F
  simpa only [mul_ite, mul_one, mul_zero] using h

theorem weights (hS : 0 < S) (F G : ℝ → ℝ) :
    ∑ i, (F (T.b i) - F (T.a i)) * (G (T.d i) - G (T.c i)) =
    (F S - F 0) * (G S - G 0) := by
  simpa only [mul_comm] using interval_weights T.vertical hS (T.slice hS F) G

theorem area (hS : 0 < S) :
    ∑ i, (T.b i - T.a i) * (T.d i - T.c i) = S^2 := by
  simpa only [sub_zero, pow_two, id_eq] using T.weights hS id id

/-- If every rectangle has some side of length w, then S/w is integral.
Orientation is arbitrary and the result holds at T-junctions. -/
theorem side_integral (hS : 0 < S) {w : ℝ} (hw : 0 < w)
    (side : ∀ i, T.b i - T.a i = w ∨ T.d i - T.c i = w) :
    ∃ q : ℕ, 0 < q ∧ S = q*w := by
  let F := fun x : ℝ => Int.fract (x / w)
  have period {u v : ℝ} (h : v-u = w) : F v - F u = 0 := by
    have he : v / w = u / w + 1 := by rw [sub_eq_iff_eq_add'.mp h, add_div, div_self hw.ne']
    simp [F,he]
  have h := T.weights hS F F
  have hz : (∑ i, (F (T.b i) - F (T.a i)) * (F (T.d i) - F (T.c i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases side i with h | h
    · rw [period h, zero_mul]
    · rw [period h, mul_zero]
  have hf := mul_self_eq_zero.mp (h.symm.trans hz)
  have hf' : Int.fract (S / w) = 0 := by simpa only [F,zero_div,Int.fract_zero,sub_zero] using hf
  obtain ⟨q,hq⟩ := Int.fract_eq_zero_iff.mp hf'
  have hqp : 0 < q := by
    have hpos := div_pos hS hw
    rw [← hq] at hpos
    exact_mod_cast hpos
  refine ⟨q.toNat, by omega, ?_⟩
  have he : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hqp.le
  rw [he,hq,div_mul_cancel₀ _ hw.ne']

end RectangleTiling
end Poly.HexStrip
