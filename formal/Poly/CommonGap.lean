module

public import Poly.CommonGapDisk

@[expose] public section

/-! The explicit two-centre separation theorem of pent6/双中心间隙.md
and the six-placement corollary. The prototype is an arbitrary set and
the cover may overlap. -/

noncomputable section
namespace Poly.TwoCenters
open Set Hepta Complex Gap
open scoped ComplexConjugate
variable {n k : ℕ} {Q : Set ℂ} {x : ℂ}

/-- The two linear parts differ by a factor of −1. -/
def Opposing (f h : Iso) : Prop := ∀ z, h z - h 0 = -(f z - f 0)

theorem Opposing.meet {f h : Iso} (hh : Opposing f h) :
    ∃ x, ∀ z, f z = h z ↔ z = x := by
  refine ⟨f.symm ((f 0+h 0)/2), fun z => ?_⟩
  rw [f.eq_symm_apply]
  constructor
  · intro hz
    linear_combination (hh z + hz) / 2
  · intro hz
    linear_combination 2 * hz - hh z

/-- For every candidate pair of centres, some image of the common
input point misses both closed disks of the advertised radius. -/
theorem three_images_gap (hn : 3 ≤ n) (ho : Odd n)
    (f : Fin k → Iso) (hc : (⋃ i, f i '' Q) = frame n 1)
    {i j : Fin k} (ht : ∀ z, f j z = f i x + f i x - f i z) (A B : ℂ) :
    ∃ l, epsilon n k < dist (f l x) A ∧ epsilon n k < dist (f l x) B := by
  have sub (l) : f l '' Q ⊆ frame n 1 :=
    (subset_iUnion (fun i => f i '' Q) l).trans hc.subset
  refine admissible_gap (q := fun l => f l x) (g := fun l => (f l).symm.trans (f i))
    hn ho ?_ A B
  intro z hz
  rw [← hc] at hz
  obtain ⟨l,hl⟩ := mem_iUnion.mp hz
  exact ⟨l, admissible_of_pair (sub i) (sub j) ht (f l) hl⟩

/-- Main theorem, stated directly in terms of the two opposite linear
parts. The input where the two isometries agree is unique. -/
theorem opposite_gap (hn : 3 ≤ n) (ho : Odd n)
    (f : Fin k → Iso) (hc : (⋃ i, f i '' Q) = frame n 1)
    {i j : Fin k} (hh : Opposing (f i) (f j)) :
    0 < epsilon n k ∧ ∃ x, (∀ z, f i z = f j z ↔ z = x) ∧
      ∀ A B, ∃ l, epsilon n k < dist (f l x) A ∧ epsilon n k < dist (f l x) B := by
  obtain ⟨x,hx⟩ := hh.meet
  refine ⟨epsilon_pos hn k,x,hx,three_images_gap (i := i) (j := j) hn ho f hc ?_⟩
  intro z
  linear_combination hh z - hh x - ((hx x).mpr rfl)

private theorem im_dist (y : ℂ) : dist y (y.re:ℂ) = |y.im| := by
  rw [dist_eq_norm, show y-(y.re:ℂ) = (y.im:ℂ)*I by linear_combination -(re_add_im y),
    norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

/-- Six placements I, the half-turn at d, g and their mirrors in the
real axis. The same explicit epsilon bounds all three obstructions. -/
theorem mirror_six_gap (hn : 3 ≤ n) (ho : Odd n) (d : ℂ) (g : Iso)
    (hc : let W := Q ∪ chordTurn d d '' Q ∪ g '' Q
          W ∪ Hepta.flip W = frame n 1) :
    epsilon n 6 < dist (g d) d ∧ epsilon n 6 < dist (g d) (conj d) ∧
      epsilon n 6 < max |d.im| |(g d).im| := by
  let E := IsometryEquiv.refl ℂ
  let J := chordTurn d d
  let C := conjLIE.toIsometryEquiv
  let F : Fin 6 → Iso := ![E,J,g,C,J.trans C,g.trans C]
  have hF : range F = {E,J,g,C,J.trans C,g.trans C} := by
    ext f
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [F]
    · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
  have cover : (⋃ i, F i '' Q) = frame n 1 := by
    change (Q ∪ J '' Q ∪ g '' Q) ∪ C '' (Q ∪ J '' Q ∪ g '' Q) = frame n 1 at hc
    rw [← hc, ← biUnion_range (f := F) (g := fun h : Iso => h '' Q), hF]
    have he : E '' Q = Q := image_id' _
    have hf (f : Iso) : f.trans C '' Q = C '' (f '' Q) := (image_image C f Q).symm
    simp [he,hf,image_union,union_assoc,union_comm,union_left_comm]
  have ht (z : ℂ) : F 1 z = F 0 d + F 0 d - F 0 z := rfl
  have hit := three_images_gap hn ho F cover ht
  have key (i : Fin 6) : F i d = d ∨ F i d = conj d ∨ F i d = g d ∨ F i d = conj (g d) := by
    fin_cases i <;> first | exact .inl rfl | simp [F,J,C]
  obtain ⟨i,hi,hj⟩ := hit d (conj d)
  have hp := epsilon_pos hn 6
  have hpair : epsilon n 6 < dist (g d) d ∧ epsilon n 6 < dist (g d) (conj d) := by
    rcases key i with h | h | h | h
    · rw [h,dist_self] at hi
      linarith
    · rw [h,dist_self] at hj
      linarith
    · rw [h] at hi hj
      exact ⟨hi,hj⟩
    · rw [h,dist_conj_conj] at hj
      rw [h, ← dist_conj_conj (conj (g d)) d, conj_conj] at hi
      exact ⟨hj,hi⟩
  refine ⟨hpair.1,hpair.2,?_⟩
  obtain ⟨j,h₁,h₂⟩ := hit (d.re:ℂ) ((g d).re:ℂ)
  have hem (z : ℂ) : dist (conj z) (z.re:ℂ) = |z.im| := by
    rw [← conj_ofReal, dist_conj_conj, im_dist]
  rcases key j with h | h | h | h
  · rw [h,im_dist] at h₁
    exact lt_max_of_lt_left h₁
  · rw [h,hem] at h₁
    exact lt_max_of_lt_left h₁
  · rw [h,im_dist] at h₂
    exact lt_max_of_lt_right h₂
  · rw [h,hem] at h₂
    exact lt_max_of_lt_right h₂

end Poly.TwoCenters

namespace Poly.Dissection
open Set Hepta TwoCenters TwoCenters.Gap
variable {n k : ℕ}

theorem three_images_gap_of_halfturn (D : Dissection n k) (hn : 3 ≤ n) (ho : Odd n)
    {i j : Fin k} {q : ℂ} (ht : D.rel i j = chordTurn q q) (A B : ℂ) :
    ∃ l, epsilon n k < dist (D.rel i l q) A ∧ epsilon n k < dist (D.rel i l q) B := by
  have he (z : ℂ) : D.f j z = D.f i ((D.f i).symm q) + D.f i ((D.f i).symm q) - D.f i z := by
    rw [IsometryEquiv.apply_symm_apply]
    simpa [rel] using congrArg (fun g : Iso => g (D.f i z)) ht
  exact three_images_gap hn ho D.f D.cover he A B

end Poly.Dissection
