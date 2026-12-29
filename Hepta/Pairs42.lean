module
public import Hepta.Exact42
public import Hepta.Relay

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Jet Module Function Finset

/-- Frequencies (j+2,j+4), with j+3 a multiple of 3. The pair at
i=0 straddles the real character 0 or 21. -/
def startAt (o : Bool) (i : Fin 7) : ℕ := (if o then 39 else 18) + 6*i.val

theorem covers : ∀ o, ∀ k : Fin 42, mainFreq o k.val = true →
    ∃ i : Fin 7, (startAt o i + 2)%42 = k.val ∨ (startAt o i + 4)%42 = k.val :=
  by decide +kernel

theorem short_modes : ∀ w ∈ runs, w.extra = false → w.triple = false := by decide +kernel

theorem local_modes : ∀ o, ∀ i : Fin 7, let j := startAt o i
    mainFreq o j = false ∧ mainFreq o (j+1) = false ∧ mainFreq o (j+2) = true ∧
      mainFreq o (j+3) = false ∧ mainFreq o (j+4) = true ∧
      mainFreq o (j+5) = false ∧ mainFreq o (j+6) = false := by decide +kernel

theorem pick_reduce {m} [NeZero m] (j : ℕ) (v : Profile m) :
    pick (j%m) v = pick j v := by
  funext b
  simp only [pick_apply,inv_pow,pow_mod_eq (xy_pow _)]

namespace Pose
variable {L : Layout 7} {z : ℂ} {w : Run} (h : Pose L z w)

theorem regular (hw : w ∈ runs) (he : w.extra = false)
    {j} (hj : mainFreq w.side j = false) : (h.diag.base j).det ≠ 0 := by
  intro hd
  have ht := (h.modes hw hd).1
  simp [Run.active,he,hj,short_modes w hw he] at ht

abbrev space (h : Pose L z w) := h.diag.stable both

def amp (j : ℕ) : h.space →ₗ[ℂ] ℂ :=
  (h.diag.base j).b⁻¹ • (LinearMap.proj false).comp ((pick j).comp h.space.subtype)

theorem amp_eq (j) (x : h.space) :
    h.amp j x = h.diag.amplitude j (fun t => pick t x.val) := by
  simp [amp,Diagram.amplitude,div_eq_mul_inv,mul_comm]

def P (i : Fin 7) : h.space →ₗ[ℂ] ℂ := h.amp (startAt w.side i + 2)
def Q (i : Fin 7) : h.space →ₗ[ℂ] ℂ := h.amp (startAt w.side i + 4)

theorem separate (hw : w ∈ runs) (he : w.extra = false)
    (x : h.space) (hx : ∀ i, h.P i x = 0 ∧ h.Q i x = 0) : x = 0 := by
  obtain ⟨v,y,hs⟩ := h.diag.strand_exists x.property
  have ha (j) (hj : mainFreq w.side j = true) (hz : h.amp j x = 0) : pick (j%42) x.val = 0 := by
    have hq := hs.resolved h.axis (h.modes hw (h.singular hw hj)).2
    rw [h.amp_eq] at hz
    rw [pick_reduce,hq,hz,zero_smul]
  apply Subtype.ext
  apply pick_separate x.val
  intro k
  cases hk : mainFreq w.side k.val
  · exact hs.absent h.axis (h.regular hw he hk)
  obtain ⟨i,hi⟩ := covers _ _ hk
  obtain ⟨_,_,h₂,_,h₄,_,_⟩ := local_modes w.side i
  rcases hi with hi|hi
  · rw [← hi]
    exact ha _ h₂ (hx i).1
  · rw [← hi]
    exact ha _ h₄ (hx i).2

def residual (i : Fin 7) : Residual := h.diag.relay (startAt w.side i)

theorem imposed (hw : w ∈ runs) (he : w.extra = false) (i : Fin 7) (x : h.space) :
    (h.residual i).holds (h.P i x) (h.Q i x) := by
  obtain ⟨v,y,hs⟩ := h.diag.strand_exists x.property
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := local_modes w.side i
  have a := h.singular hw h₂
  have b := h.singular hw h₄
  rw [P,Q,h.amp_eq,h.amp_eq]
  exact hs.pair h.axis (h.regular hw he h₀) (h.regular hw he h₁) a
    (h.regular hw he h₃) b (h.regular hw he h₅) (h.regular hw he h₆)
    (h.modes hw a).2 (h.modes hw b).2

theorem eight : 8 ≤ finrank ℂ h.space := by
  have hg : 4 * groups 42 = 8 := by unfold groups; decide
  rw [← hg]
  exact h.diag.stable_bound both h.realizes (by decide)

/-- A rank obstruction valid for all 20 fourteen-frequency cases.
If only the central pair can carry two independent leading amplitudes,
all six other pairs must carry at least one. -/
theorem quadratic (hw : w ∈ runs) (he : w.extra = false) :
    (∃ i, i ≠ 0 ∧ (h.residual i).vanishes) ∨
      ((h.residual 0).vanishes ∧ ∀ i, i ≠ 0 → (h.residual i).det = 0) := by
  have hf (i) (hi : wide h.P h.Q i) : (h.residual i).vanishes := by
    apply Residual.full
    intro a b
    obtain ⟨x,rfl,rfl⟩ := hi a b
    exact h.imposed hw he i x
  rcases seven_pairs h.P h.Q h.eight (h.separate hw he) with ⟨i,hi,hh⟩|⟨hh,hl⟩
  · exact Or.inl ⟨i,hi,hf i hh⟩
  refine Or.inr ⟨hf 0 hh,fun i hi => ?_⟩
  obtain ⟨x,hx⟩ := hl i hi
  exact Residual.reduced _ hx (h.imposed hw he i x)

end Pose
end Hepta.Q42

