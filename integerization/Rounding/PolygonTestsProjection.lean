module

public import Rounding.Wall

@[expose] public section

/-! Fourier–Motzkin elimination for nonnegative variables. The right sides
are affine functions of a planar parameter. Every projection uses the same
linear combinations on the constraint rows and on those affine functions. -/

noncomputable section
namespace Rounding.Projection

open Set
open scoped Classical
variable {ι α : Type}

private abbrev Rows (c : ι → ℝ) :=
  {i // 0 ≤ c i} ⊕ ({i // c i < 0} × {j // 0 < c j})

private def project {β : Type} [AddCommGroup β] [Module ℝ β] (c : ι → ℝ) (f : ι → β) :
    Rows c → β
  | .inl i => f i
  | .inr (i,j) => c j • f i - c i • f j

/-- The retained rows include the zero-coefficient rows and the upper
bounds tested against zero. The paired rows compare each lower bound
with each upper bound. -/
private theorem one_variable [Fintype ι] (c b : ι → ℝ) :
    (∃ r : ℝ, 0 ≤ r ∧ ∀ i, c i * r ≤ b i) ↔ ∀ i, 0 ≤ project c b i := by
  constructor
  · rintro ⟨r, hr, hall⟩ (i | ⟨i,j⟩)
    · exact (mul_nonneg i.property hr).trans (hall i)
    · change 0 ≤ c j * b i - c i * b j
      rw [sub_nonneg]
      calc
        _ ≤ c i * (c j * r) := mul_le_mul_of_nonpos_left (hall j) i.property.le
        _ = c j * (c i * r) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hall i) j.property.le
  · intro hall
    let lo := Finset.univ.filter fun i => c i < 0
    let bounds := insert (0 : ℝ) (lo.image fun i => b i / c i)
    have hz : 0 ∈ bounds := Finset.mem_insert_self _ _
    have hne : bounds.Nonempty := ⟨0, hz⟩
    refine ⟨bounds.max' hne, Finset.le_max' bounds _ hz, ?_⟩
    intro j
    rcases lt_trichotomy (c j) 0 with hj | hj | hj
    · rw [mul_comm, ← div_le_iff_of_neg hj]
      exact Finset.le_max' bounds _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩))
    · rw [hj, zero_mul]
      exact hall (.inl ⟨j, hj.ge⟩)
    · rw [mul_comm, ← le_div_iff₀ hj]
      apply Finset.max'_le
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact div_nonneg (hall (.inl ⟨j, hj.le⟩)) hj.le
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hneg := (Finset.mem_filter.mp hi).2
      have h : 0 ≤ c j * b i - c i * b j := hall (.inr (⟨i,hneg⟩, ⟨j,hj⟩))
      rw [div_le_iff_of_neg hneg, div_mul_eq_mul_div, div_le_iff₀ hj, mul_comm, mul_comm (b i)]
      exact sub_nonneg.mp h

/-- A finite linear system in nonnegative weights. -/
def feasible (s : Finset α) (A : ι → α → ℝ) (b : ι → ℂ →ᵃ[ℝ] ℝ) (x : ℂ) : Prop :=
  ∃ w : α → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∀ i, ∑ v ∈ s, A i v * w v ≤ b i x

private theorem projection_row (s : Finset α) (A : ι → α → ℝ) (b : ι → ℂ →ᵃ[ℝ] ℝ)
    (x : ℂ) (w : α → ℝ) (c : ι → ℝ) (k : Rows c) :
    project c (fun i => b i x - ∑ v ∈ s, A i v * w v) k =
      project c b k x - ∑ v ∈ s, project c A k v * w v := by
  rcases k with i | ⟨i,j⟩
  · rfl
  · change c j * (b i x - ∑ v ∈ s, A i v * w v) - c i * (b j x - ∑ v ∈ s, A j v * w v) =
      c j * b i x - c i * b j x - ∑ v ∈ s, (c j * A i v - c i * A j v) * w v
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

private theorem project_insert [Fintype ι] (s : Finset α) (v : α) (hv : v ∉ s)
    (A : ι → α → ℝ) (b : ι → ℂ →ᵃ[ℝ] ℝ) :
    feasible (insert v s) A b =
      feasible s (project (fun i => A i v) A) (project (fun i => A i v) b) := by
  let c := fun i => A i v
  funext x
  apply propext
  have step (w : α → ℝ) :
      (∃ r : ℝ, 0 ≤ r ∧ ∀ i, c i * r ≤ b i x - ∑ y ∈ s, A i y * w y) ↔
        ∀ k, ∑ y ∈ s, project c A k y * w y ≤ project c b k x := by
    rw [one_variable]
    exact forall_congr' fun k => by rw [projection_row, sub_nonneg]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, fun y hy => hw y (Finset.mem_insert_of_mem hy),
      (step w).mp ⟨w v, hw v (Finset.mem_insert_self _ _), ?_⟩⟩
    intro i
    rw [le_sub_iff_add_le]
    simpa only [Finset.sum_insert hv, c] using h i
  · rintro ⟨w, hw, h⟩
    obtain ⟨r, hr, hh⟩ := (step w).mpr h
    let w' := Function.update w v r
    have he (y : α) (hy : y ∈ s) : w' y = w y :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨w', ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simpa [w'] using hr
      · rw [he y hy]
        exact hw y hy
    · intro i
      have hs : ∑ y ∈ s, A i y * w' y = ∑ y ∈ s, A i y * w y :=
        Finset.sum_congr rfl fun y hy => by rw [he y hy]
      rw [Finset.sum_insert hv, hs, show w' v = r from Function.update_self _ _ _]
      exact le_sub_iff_add_le.mp (hh i)

theorem piecewise (s : Finset α) :
    ∀ {ι : Type} [Fintype ι] (A : ι → α → ℝ) (b : ι → ℂ →ᵃ[ℝ] ℝ),
      Piecewise univ (feasible s A b) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ A b
    refine ⟨Finset.univ.image (fun i => -b i), ?_⟩
    intro x _ y _ he
    have hh (i : ι) : 0 ≤ b i x ↔ 0 ≤ b i y := by
      have hi : 0 < -b i x ↔ 0 < -b i y := he _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simpa only [neg_pos, not_lt] using not_congr hi
    simpa [feasible] using propext (forall_congr' hh)
  | insert v s hv ih =>
    intro ι _ A b
    rw [project_insert s v hv]
    exact ih _ _

end Rounding.Projection
