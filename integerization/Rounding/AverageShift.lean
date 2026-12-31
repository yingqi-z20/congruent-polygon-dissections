module

public import Rounding.AverageBand

/-! Shifting the cutoff by a bounded lattice vector only affects a thin
boundary layer of the window. The estimates allow parallel edges. -/

@[expose] public section
noncomputable section
namespace Rounding
open scoped Classical
variable {d K b : ℕ} {E I : Type}

/-- Number of elements lying over a prescribed collection of lattice sites. -/
theorem card_over_sites {s : Finset E} {p : E → Grid d}
    (hf : ∀ x, (s.filter fun e => p e = x).card ≤ K) (t : Finset (Grid d)) :
    (s.filter fun e => p e ∈ t).card ≤ t.card * K := by
  let g (x : Grid d) := s.filter fun e => p e = x
  have h : (s.filter fun e => p e ∈ t) ⊆ t.biUnion g := by
    intro e he
    obtain ⟨hes,het⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨p e,het,Finset.mem_filter.mpr ⟨hes,rfl⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  simpa only [smul_eq_mul] using t.sum_le_card_nsmul (fun x => (g x).card) K (fun x _ => hf x)

namespace Average

theorem abs_sum_bound (s : Finset I) {f : I → ℝ} {L : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ L) :
    |∑ i ∈ s, f i| ≤ (s.card : ℝ) * L := by
  refine (Finset.abs_sum_le_sum_abs f s).trans ?_
  simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul (fun i => |f i|) L h

theorem abs_sum_sites {s : Finset E} {p : E → Grid d} {f : E → ℝ} {L : ℝ}
    (hf : ∀ x, (s.filter fun e => p e = x).card ≤ K) (t : Finset (Grid d))
    (hL : 0 ≤ L) (h : ∀ e ∈ s, |f e| ≤ L)
    (hz : ∀ e ∈ s, p e ∉ t → f e = 0) :
    |∑ e ∈ s, f e| ≤ (t.card : ℝ) * K * L := by
  let S := s.filter fun e => p e ∈ t
  have sub : S ⊆ s := Finset.filter_subset _ _
  rw [← Finset.sum_subset sub (fun e he hn => hz e he (fun hh =>
    hn (Finset.mem_filter.mpr ⟨he,hh⟩)))]
  refine (abs_sum_bound S (fun e he => h e (sub he))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_over_sites hf t) hL

theorem cutoff_shift {s : Finset E} {p : E → Grid d} {f : E → ℝ} {L : ℝ}
    (hf : ∀ x, (s.filter fun e => p e = x).card ≤ K)
    (hL : 0 ≤ L) (h : ∀ e ∈ s, |f e| ≤ L)
    (x : Grid d) {u : Grid d} (hu : u ∈ box 0 b) (r : ℕ) :
    |(∑ e ∈ s, if p e + u ∈ box x r then f e else 0) -
      (∑ e ∈ s, if p e ∈ box x r then f e else 0)| ≤
      ((boxBand x r b).card : ℝ) * K * L := by
  rw [← Finset.sum_sub_distrib]
  apply abs_sum_sites hf (boxBand x r b) hL
  · intro e he
    split <;> split <;> simp [h e he,hL]
  · intro e _ hn
    simp only [boxBand_eq_outside hu hn, sub_self]

end Average
end Rounding
