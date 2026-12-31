module

public import Poly.AreaResidual

@[expose] public section

/-! An endpoint version of the area lemma for integral polygon chains.
The two hypotheses test rotation invariance and reduction modulo shifts
only against directional endpoint sums. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Diam

structure Chain (ι : Type*) where
  part : ι → Set ℂ
  weight : ι → ℤ
  region : ∀ i, Region (part i)

namespace Chain
variable {ι : Type*} [Fintype ι] {s : ℕ} {d : ℂ} (X : Chain ι)

def value (V : Set ℂ → ℂ) : ℂ := ∑ i, X.weight i • V (X.part i)

def Symmetric (s : ℕ) : Prop :=
  ∀ u : Circle, (u:ℂ)^s = 1 → ∀ d : ℂ, d ≠ 0 → ∀ w : ℂ → ℂ,
    X.value (fun P => ev d w (turn u P)) = X.value (ev d w)

/-- The tests unchanged by permitted translations that vanish on every
chain whose endpoints lie in the translation group. -/
def Reduced (L : Shifts s) : Prop :=
  ∀ d : ℂ, d ≠ 0 → ∀ w : ℂ → ℂ,
    (∀ P, Region P → ∀ t ∈ L.P, ev d w (shift t P) = ev d w P) →
    (∀ a ∈ L.P, ∀ b ∈ L.P, foot d a = foot d b → w a = w b) →
      X.value (ev d w) = 0

variable (L : Shifts s)

/-- Use both orientations of each line. -/
private def slice (d : ℂ) := X.value (ev d (L.adjusted d))

private theorem slice_mem (hs : 0 < s) (hx : X.Reduced L) (hd : d ≠ 0) :
    X.slice L d ∈ L.values := by
  have he := hx d hd (L.residual d)
    (fun _ hp _ ht => L.residual_shift hs hd hp ht)
    (fun _ ha _ hb => L.residual_same hd ha hb)
  rw [slice,← sub_zero (X.value _),← he,value,value,← Finset.sum_sub_distrib]
  apply L.values.sum_mem
  intro i _
  rw [← zsmul_sub]
  exact L.values.zsmul_mem (L.adjusted_slice hs hd (X.region i)) _

private theorem slice_finite (hd : d ≠ 0) :
    HasFiniteSupport (fun y : Circle => X.slice L ((y:ℂ)*d)) := by
  apply (finite_iUnion fun i => ev_finite_angle (X.region i) hd L.adjusted).subset
  intro y hy
  by_contra h
  apply hy
  apply Finset.sum_eq_zero
  intro i _
  have he : ev ((y:ℂ)*d) (L.adjusted ((y:ℂ)*d)) (X.part i) = 0 :=
    by_contra fun he => h (mem_iUnion.mpr ⟨i,he⟩)
  rw [he,smul_zero]

private theorem slice_sum (hd : d ≠ 0) :
    (∑ᶠ y : Circle, X.slice L ((y:ℂ)*d)) = X.value (totalArea d) := by
  unfold slice value
  rw [finsum_sum_comm Finset.univ (fun y : Circle => fun i =>
    X.weight i • ev ((y:ℂ)*d) (L.adjusted ((y:ℂ)*d)) (X.part i))
    (fun i _ => (ev_finite_angle (X.region i) hd L.adjusted).zsmul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_finsum,L.adjusted_total hd (X.region i)]

/-- The weighted area divided by the orbit size belongs to the integral
span of the permitted determinants. -/
theorem area_mem (ho : Odd s) (hrot : X.Symmetric s) (hred : X.Reduced L) (hd : d ≠ 0) :
    X.value (totalArea d) / (2*s:ℂ) ∈ L.values := by
  rw [← X.slice_sum L hd]
  apply angular_divide ho.pos ho _ _ (X.slice_finite L hd)
  · intro y
    simp only [Circle.coe_neg,neg_mul,slice,value,L.adjusted_neg]
  · intro u hu y
    have hd' := mul_ne_zero (Circle.coe_ne_zero u) (mul_ne_zero (Circle.coe_ne_zero y) hd)
    rw [Circle.coe_mul,mul_assoc,slice,← hrot u hu _ hd']
    simp only [value,L.adjusted_turn ho.pos hu,slice]
  · exact fun y => X.slice_mem L ho.pos hred (mul_ne_zero (Circle.coe_ne_zero y) hd)

end Chain
end Poly.Area
