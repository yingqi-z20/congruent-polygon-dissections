module
public import Hepta.Pairs42

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Module Function

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (P Q : Fin 7 → V →ₗ[ℂ] ℂ)

/-- With no wide pair away from zero, one can prescribe either amplitude
at zero while setting all amplitudes at other pairs to zero. -/
theorem seven_pure (hd : 8 ≤ finrank ℂ V)
    (h : ∀ x, (∀ i, P i x = 0 ∧ Q i x = 0) → x = 0)
    (hn : ∀ i, i ≠ 0 → ¬wide P Q i) :
    ∃ x, P 0 x = 1 ∧ (∀ i, Q i x = 0) ∧ ∀ i, i ≠ 0 → P i x = 0 := by
  have ht (i : Fin 7) : ∃ T : V →ₗ[ℂ] ℂ, ∀ x, T x = 0 →
      Q i x = 0 ∧ (i ≠ 0 → P i x = 0) := by
    by_cases hi : i = 0
    · exact ⟨Q i,fun _ he => ⟨he,fun hf => (hf hi).elim⟩⟩
    obtain ⟨T,hT⟩ := one_observer P Q i (hn i hi)
    exact ⟨T,fun x he => ⟨(hT x he).2,fun _ => (hT x he).1⟩⟩
  choose T hT using ht
  have hv : ¬∀ x, (∀ i, T i x = 0) → x = 0 := seven_inadequate hd T
  push Not at hv
  obtain ⟨x,hx,hne⟩ := hv
  have hp : P 0 x ≠ 0 := by
    intro e
    apply hne
    apply h
    intro i
    exact ⟨if hi : i = 0 then hi ▸ e else (hT i x (hx i)).2 hi,(hT i x (hx i)).1⟩
  exact ⟨(P 0 x)⁻¹ • x,by simp [hp],fun i => by simp [(hT i x (hx i)).1],
    fun i hi => by simp [(hT i x (hx i)).2 hi]⟩

end Hepta.Jet
namespace Hepta.Q42
open Jet

def pivot (o : Bool) := if o then 41 else 20

theorem center_eq (o) : startAt o 0 + 2 = pivot o := by cases o <;> rfl

def spike (m j : ℕ) (a : Duo) (k : ℕ) : Duo := if k%m = j%m then a else 0

theorem offsets : ∀ o, ∀ i : Fin 7,
    ((startAt o i + 2)%42 = pivot o % 42 ↔ i = 0) ∧
    (startAt o i + 4)%42 ≠ pivot o % 42 := by decide +kernel

namespace Pose
variable {L : Layout 7} {z : ℂ} {w : Run} (h : Pose L z w)
def isolated : ℕ → Duo := spike 42 (pivot w.side) (h.diag.base (pivot w.side)).R

theorem pure (hw : w ∈ runs) (he : w.extra = false)
    (hn : ∀ i, i ≠ 0 → ¬(h.residual i).vanishes) :
    ∃ x : h.space, ∀ j, pick j x.val = h.isolated j := by
  have ht (i) (hi : i ≠ 0) : ¬wide h.P h.Q i := by
    intro hf
    apply hn i hi
    apply Residual.full
    intro a b
    obtain ⟨x,rfl,rfl⟩ := hf a b
    exact h.imposed hw he i x
  obtain ⟨x,hp,hq,hz⟩ := seven_pure h.P h.Q h.eight (h.separate hw he) ht
  obtain ⟨v,y,hs⟩ := h.diag.strand_exists x.property
  have ha (j) (hj : mainFreq w.side j = true) : pick j x.val = (h.amp j x) • (h.diag.base j).R := by
    rw [h.amp_eq]
    exact hs.resolved h.axis (h.modes hw (h.singular hw hj)).2
  refine ⟨x,fun j => ?_⟩
  have hc : mainFreq w.side (pivot w.side%42) = true := by cases w.side <;> decide
  rw [← pick_reduce j,isolated,spike]
  by_cases hj : j%42 = pivot w.side % 42
  · rw [ite_eq_left hj,hj,pick_reduce,← center_eq,ha _ (local_modes _ 0).2.2.1,
      show h.amp (startAt w.side 0 + 2) x = 1 from hp,one_smul]
  rw [ite_eq_right hj]
  cases hk : mainFreq w.side (j%42)
  · exact hs.absent h.axis (h.regular hw he hk)
  obtain ⟨i,hi⟩ := covers w.side ⟨j%42,Nat.mod_lt _ (by decide)⟩ hk
  obtain ⟨_,_,h₂,_,h₄,_,_⟩ := local_modes w.side i
  change _ = j%42 ∨ _ = j%42 at hi
  rcases hi with hi|hi
  · have hn : i ≠ 0 := fun e => hj (hi.symm.trans ((offsets w.side i).1.mpr e))
    rw [← hi,pick_reduce,ha _ h₂,
      show h.amp (startAt w.side i+2) x = 0 from hz i hn,zero_smul]
  · rw [← hi,pick_reduce,ha _ h₄,
      show h.amp (startAt w.side i+4) x = 0 from hq i,zero_smul]

end Pose
end Hepta.Q42

