module

public import Poly.AreaDensity

@[expose] public section

/-! The endpoint formula equals the signed Lebesgue area with its
explicit normalization, including on arbitrary overlapping unions. -/

noncomputable section
namespace Poly.Area
open Set Hepta Complex MeasureTheory Filter TriGrid Diam

namespace Chain

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Chain ι) (Y : Chain κ) {d : ℂ}

def single {P : Set ℂ} (hp : Region P) : Chain Unit where
  part _ := P
  weight _ := 1
  region _ := hp

def empty : Chain Empty where
  part := Empty.elim
  weight := Empty.elim
  region i := Empty.elim i

@[simp] theorem single_density {P : Set ℂ} (hp : Region P) : (single hp).density = mark P := by
  funext z
  simp [density,single]

@[simp] theorem empty_density : empty.density = 0 := by
  funext z
  simp [density]

def minus : Chain (ι ⊕ κ) where
  part := Sum.elim X.part Y.part
  weight := Sum.elim X.weight (fun j => -Y.weight j)
  region
    | .inl i => X.region i
    | .inr j => Y.region j

theorem minus_density : (X.minus Y).density = X.density-Y.density := by
  funext z
  simp [density,minus,Fintype.sum_sum_type,sub_eq_add_neg]

theorem minus_flow (d z : ℂ) :
    (X.minus Y).flow d z = X.flow d z - Y.flow d z := by
  simp [flow,minus,Fintype.sum_sum_type,sub_eq_add_neg]

def calibrated : Prop :=
  ∀ i, ∀ d : ℂ, d ≠ 0 → totalArea d (X.part i) = 8*I*(volume.real (X.part i):ℂ)

theorem calibrated_formula (h : X.calibrated) (hd : d ≠ 0) :
    X.value (totalArea d) = 8*I*(X.area:ℂ) := by
  rw [value,area_eq_sum,ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i _ hd,zsmul_eq_mul,ofReal_mul,ofReal_intCast]
  ring

theorem represent {f : ℂ → ℤ} (h : Span f) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : Chain ι), Y.calibrated ∧ Y.density =ᵐ[volume] f := by
  induction h with
  | zero =>
    exact ⟨Empty,inferInstance,empty,fun i => Empty.elim i,by simp⟩
  | triangle a b c =>
    by_cases ht : (interior (tri a b c)).Nonempty
    · refine ⟨Unit,inferInstance,single (cell_region (triangle_cell ht)),
        fun _ _ hd => triangle_area hd ht,?_⟩
      simp
    · refine ⟨Empty,inferInstance,empty,fun i => Empty.elim i,?_⟩
      have he := (thin_zero (convex_convexHull ℝ _) ht).symm
      simpa using he
  | sub _ _ h₁ h₂ =>
    obtain ⟨ι,f,X,hX,hx⟩ := h₁
    obtain ⟨κ,g,Y,hY,hy⟩ := h₂
    refine ⟨ι ⊕ κ,inferInstance,X.minus Y,?_,by rw [minus_density]; exact hx.sub hy⟩
    rintro (i|j)
    · exact hX i
    · exact hY j
  | congr _ h ih =>
    obtain ⟨ι,f,X,hX,hx⟩ := ih
    exact ⟨ι,f,X,hX,hx.trans h⟩

theorem region_formula {P : Set ℂ} (hp : Region P) (hd : d ≠ 0) :
    totalArea d P = 8*I*(volume.real P:ℂ) := by
  obtain ⟨ι,f,Y,hY,he⟩ := represent (span_region hp)
  have h : Y.density =ᵐ[volume] (single hp).density := by simpa using he
  have hm := Y.calibrated_formula hY hd
  rw [Y.total_congr _ h hd,Y.area_congr _ h,area_eq_sum] at hm
  simpa [value,single] using hm

theorem formula (hd : d ≠ 0) : X.value (totalArea d) = 8*I*(X.area:ℂ) :=
  X.calibrated_formula (fun i _ hd => region_formula (X.region i) hd) hd

end Chain
end Poly.Area
