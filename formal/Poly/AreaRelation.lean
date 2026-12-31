module

public import Poly.AreaChain

@[expose] public section

/-! A sufficient condition for the area theorem in terms of actual
endpoint data. A nonzero multiple of the chain differs from a chain
supported on the translation group by finitely many translation differences. -/

noncomputable section
namespace Poly.Area.Chain
open Hepta Set Complex Function Diam

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ℕ} (X : Chain ι) (Y : Chain κ)
  (L : Shifts s) {d : ℂ}

def flow (d z : ℂ) : ℤ := ∑ i, X.weight i • tip (X.part i) z d

theorem finite_flow (hd : d ≠ 0) : HasFiniteSupport (X.flow d) := by
  apply (finite_iUnion fun i => (X.region i).finite_tip hd).subset
  intro z hz
  by_contra h
  apply hz
  apply Finset.sum_eq_zero
  intro i _
  have he : tip (X.part i) z d = 0 := by_contra fun he => h (mem_iUnion.mpr ⟨i,he⟩)
  rw [he,smul_zero]

theorem value_eq_flow (hd : d ≠ 0) (w : ℂ → ℂ) :
    X.value (ev d w) = ∑ᶠ z, X.flow d z • w z := by
  simp only [flow,Finset.sum_smul,smul_assoc]
  rw [finsum_sum_comm Finset.univ (fun z => fun i => X.weight i • (tip (X.part i) z d • w z))
    (fun i _ => (finite_ev (X.region i) hd w).zsmul _)]
  simp only [value,ev,smul_finsum]

def onShifts : Prop := ∀ d : ℂ, d ≠ 0 → ∀ z, X.flow d z ≠ 0 → z ∈ L.P

theorem value_zero_of_onShifts (hx : X.onShifts L) (hd : d ≠ 0)
    (w : ℂ → ℂ) (hw : ∀ a ∈ L.P, ∀ b ∈ L.P, foot d a = foot d b → w a = w b) :
    X.value (ev d w) = 0 := by
  let pick (r : ℂ) := Shifts.select {x | x ∈ L.P ∧ foot d x = r}
  let v (z : ℂ) := w (pick (foot d z))
  have he : X.value (ev d w) = X.value (ev d v) := by
    rw [X.value_eq_flow hd,X.value_eq_flow hd]
    apply finsum_congr
    intro z
    by_cases hz : X.flow d z = 0
    · rw [hz,zero_smul,zero_smul]
    have hz' := hx d hd z hz
    have hp : pick (foot d z) ∈ {x | x ∈ L.P ∧ foot d x = foot d z} :=
      Shifts.select_mem ⟨z,hz',rfl⟩
    exact congrArg (X.flow d z • ·) (hw z hz' _ hp.1 hp.2.symm)
  rw [he,value]
  apply Finset.sum_eq_zero
  intro i _
  have hv : ev d v (X.part i) = 0 :=
    tip_weighted_sum (X.region i) hd v (fun _ _ h => congrArg (w ∘ pick) (foot_same hd h))
  rw [hv,smul_zero]

theorem reduced_of_onShifts (hx : X.onShifts L) : X.Reduced L :=
  fun _ hd w _ hw => X.value_zero_of_onShifts L hx hd w hw

def translated (t : ι → ℂ) : Chain ι where
  part i := shift (t i) (X.part i)
  weight := X.weight
  region i := shift_region (X.region i) _

/-- Exact equation of directional endpoint multiplicities, valid even at
a subdivision point or where several edges coincide. -/
def ModShifts (m : ℤ) : Prop :=
  ∃ k : ℕ, ∃ Z : Chain (Fin k), ∃ t : Fin k → ℂ, (∀ i, t i ∈ L.P) ∧
    ∀ d : ℂ, d ≠ 0 → ∀ z, m • X.flow d z =
      Y.flow d z + ((Z.translated t).flow d z - Z.flow d z)

theorem reduced_of_modShifts {m : ℤ} (hm : m ≠ 0) (h : X.ModShifts Y L m)
    (hy : Y.onShifts L) : X.Reduced L := by
  obtain ⟨k,Z,t,ht,he⟩ := h
  intro d hd w hshift hw
  have hv := Y.reduced_of_onShifts L hy d hd w hshift hw
  have hz : (Z.translated t).value (ev d w) = Z.value (ev d w) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (Z.weight i • ·) (hshift _ (Z.region i) _ (ht i))
  have hy' : HasFiniteSupport (fun z => Y.flow d z • w z) := (Y.finite_flow hd).smul_left w
  have hz' : HasFiniteSupport (fun z => (Z.translated t).flow d z • w z) := ((Z.translated t).finite_flow hd).smul_left w
  have hz'' : HasFiniteSupport (fun z => Z.flow d z • w z) := (Z.finite_flow hd).smul_left w
  have hsub : HasFiniteSupport (fun z => (Z.translated t).flow d z • w z - Z.flow d z • w z) :=
    hz'.sub hz''
  have heq : m • X.value (ev d w) = 0 := by
    rw [X.value_eq_flow hd,smul_finsum]
    simp_rw [← smul_assoc,he d hd,add_smul,sub_smul]
    rw [finsum_add_distrib hy' hsub,finsum_sub_distrib hz' hz'',
      ← Y.value_eq_flow hd,← (Z.translated t).value_eq_flow hd,← Z.value_eq_flow hd,
      hv,hz,sub_self,add_zero]
  rw [zsmul_eq_mul] at heq
  exact (mul_eq_zero.mp heq).resolve_left (Int.cast_ne_zero.mpr hm)

theorem area_mem_of_modShifts {m : ℤ} (ho : Odd s) (hrot : X.Symmetric s)
    (hm : m ≠ 0) (h : X.ModShifts Y L m) (hy : Y.onShifts L) (hd : d ≠ 0) :
    X.value (totalArea d) / (2*s:ℂ) ∈ L.values :=
  X.area_mem L ho hrot (X.reduced_of_modShifts Y L hm h hy) hd

end Poly.Area.Chain
