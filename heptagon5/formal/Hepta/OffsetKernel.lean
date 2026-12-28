module
public import Hepta.PairRows

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Matrix
variable {F} {A C : ℂ} {f : Circle → ℤ}

theorem no_completion (F : Frame) (A : ℂ)
    (h : ∀ f, F.Signal f → ∃ g, F.D.matrix *ᵥ (moved A f g ∘ F.D.col) = 0) : False := by
  choose g hg using fun i => h _ (F.unit_signal i)
  let K := fun i => X ((F.peg i.1 i.2:ℂ)*A) • (moved A (F.unitWave i) (g i) ∘ F.D.col)
  apply F.too_free (e:=F.pin)
  apply freely_of_cardinal K
  · intro i
    simp [K,mulVec_smul,hg]
  intro i j
  have he : F.D.col (F.pin j) = (false,(F.pin j).2.val) := by simp [Diagram.col,pin,D]
  simp only [K,Pi.smul_apply,smul_eq_mul,Function.comp_apply,he,moved,Bool.false_eq_true,
    ↓reduceIte,F.unit_value]
  split
  next e => subst j;simp [pin,X_mul]
  simp

theorem Signal.same_dir (hf : F.Signal f) (hu : F.unified) (x : Circle) (b l : Bool) :
    ∑ i ∈ F.batch b, f (x * swapInv l (F.u i)) = 0 := by
  obtain ⟨c,hc⟩ : ∃ c, F.batch c = ∅ := by
    rcases F.common_iff.mp hu with h|h
    · exact ⟨false,card_eq_zero.mp h⟩
    exact ⟨true,card_eq_zero.mp h⟩
  rw [hf b c l x,hc,sum_empty]

theorem Signal.mixed_dir (hf : F.Signal f) (p : Side F) (x : Circle) (b l : Bool) :
    ∑ i ∈ F.batch b, f (x * swapInv l (F.u i)) = f (x * swapInv l (F.u p.z)) := by
  rw [hf b (!p.b) l x,batch,p.last,sum_singleton]

theorem common_direct (hc : F.Common C A) (hu : F.unified) : A≠conj A := by
  intro h
  apply F.no_completion A
  intro f hf
  refine ⟨fun x => -f x,?_⟩
  funext v
  rcases v with ⟨b,x⟩
  have h₁ := hf.same_dir hu x.val b false
  have h₂ := hf.same_dir hu x.val (!b) true
  simp only [swapInv_false,swapInv_true] at h₁ h₂
  rw [F.moved_rows hc,sum_neg_distrib,h₁,h₂,← h]
  simp

theorem common_mixed (hc : F.Common C A) (hu : ¬F.unified) : A+conj C≠0 := by
  intro h
  obtain ⟨p⟩ := F.side hu
  apply F.no_completion A
  intro f hf
  refine ⟨fun x => -f (x*F.u p.z),?_⟩
  funext v
  rcases v with ⟨b,x⟩
  have h₁ := hf.mixed_dir p x.val b false
  have h₂ := hf.mixed_dir p (x.val*F.u p.z) (!b) true
  simp only [swapInv_false,swapInv_true] at h₁ h₂
  rw [mul_inv_cancel_right] at h₂
  rw [F.moved_rows hc,sum_neg_distrib,h₁]
  simp_rw [mul_right_comm x.val _ (F.u p.z)]
  rw [h₂,eq_neg_of_add_eq_zero_left h]
  simp only [map_neg,starRingEnd_self_apply,mul_neg,neg_neg,Int.cast_neg,Pi.zero_apply]
  ring

theorem real_center (hh : 6<F.h) (hm : F.m≠84) (hc : F.Common C A) : C=conj C := by
  rcases axial hh hm hc with h|⟨hu,he⟩|⟨hu,he⟩
  · exact h
  · exact (common_direct hc hu he).elim
  exact (common_mixed hc hu he).elim

theorem on_mirror (F : Frame) (hh : 6<F.h) (hm : F.m≠84) :
    ∃ C A, F.Common C A ∧ C=conj C ∧ (F.unified → A≠conj A) ∧ (¬F.unified → A+conj C≠0) := by
  obtain ⟨C,A,hc⟩ := F.common hh hm
  exact ⟨C,A,hc,real_center hh hm hc,common_direct hc,common_mixed hc⟩

end Hepta.Mirror.Frame

