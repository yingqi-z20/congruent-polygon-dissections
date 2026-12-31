module

public import TrianglePieces.Diagram

@[expose] public section

/-! When the pulled-back circumcentres differ, at most two prototype
vertices can go to a polygon vertex in both placements. Charge every
other angle to the surplus at one of its two images. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta
open scoped Classical Real

variable {n k t : ℕ} {x y z c d : ℂ}

theorem chord_sum (hc : c ≠ d) (h : x ≠ y)
    (h₁ : dist x c = 1) (h₂ : dist y c = 1) (h₃ : dist x d = 1) (h₄ : dist y d = 1) :
    x+y = c+d := by
  simp only [dist_eq_norm] at *
  have h' := two_unit_circles (z := d-c) h₁ h₂ (by simpa using h)
    (by simpa using h₃) (by simpa using h₄)
  linear_combination -(h'.resolve_left (sub_ne_zero.mpr hc.symm))

namespace Diagram
variable (A : Diagram n k t) {i j : Fin k}

def center (i : Fin k) := (A.D.f i).symm 0

theorem distinct (hn : 3 ≤ n) (hd : ¬ k ∣ 2*n) : ∃ i j, A.center i ≠ A.center j := by
  by_contra! he
  let i : Fin k := ⟨0,(A.positive hn).1⟩
  apply hd
  apply A.D.center_dvd (by omega) (x := A.center i)
  intro j
  rw [he i j,center,IsometryEquiv.apply_symm_apply]

theorem radius (i : Fin k) (x : ℂ) : dist x (A.center i) = ‖A.D.f i x‖ := by
  rw [center,← (A.D.f i).dist_eq,IsometryEquiv.apply_symm_apply,dist_zero_right]

theorem on_circle (hn : 0 < n) (h : A.D.f i x ∈ verts n) : dist x (A.center i) = 1 := by
  rw [A.radius]
  exact crown_unit hn norm_one ((mem_verts hn).mp h)

theorem inside (hn : 0 < n) (hx : x ∈ A.V) (h : A.D.f i x ∉ verts n) :
    dist x (A.center i) < 1 := by
  rw [A.radius]
  have hm := A.in_frame i hx
  exact (frame_norm_le hn hm).lt_of_ne fun he => h ((mem_verts hn).mpr (unit_crown hn hm he))

def shared (i j : Fin k) := A.V.filter (fun x => A.D.f i x ∈ verts n ∧ A.D.f j x ∈ verts n)

theorem shared_card (hn : 0 < n) (hc : A.center i ≠ A.center j) :
    (A.shared i j).card ≤ 2 := by
  by_contra! hg
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hg
  simp only [shared,Finset.mem_filter] at ha hb hc'
  have t₁ := chord_sum hc hab (A.on_circle hn ha.2.1) (A.on_circle hn hb.2.1)
    (A.on_circle hn ha.2.2) (A.on_circle hn hb.2.2)
  have t₂ := chord_sum hc hac (A.on_circle hn ha.2.1) (A.on_circle hn hc'.2.1)
    (A.on_circle hn ha.2.2) (A.on_circle hn hc'.2.2)
  exact hbc (add_left_cancel (t₁.trans t₂.symm))

theorem pair_le (h : i ≠ j) (z : ℂ) : A.cost i z + A.cost j z ≤ A.full z := by
  rw [← Finset.sum_pair (f := fun u => A.cost u z) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun u _ _ => A.cost_nn u z)

private theorem transfer (i : Fin k) (g : ℂ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    ∑ x ∈ A.V, g (A.D.f i x) ≤ ∑ z ∈ A.U, g z :=
  Finset.sum_le_sum_of_injOn _ (A.D.f i).injective.injOn
    (Finset.image_subset_iff.mpr fun _ hx => A.inU i hx)
    (fun _ _ => le_rfl) (fun z _ _ => hg z)

theorem charge (hn : 3 ≤ n) (hc : A.center i ≠ A.center j) :
    (t:ℝ)*π ≤ ((k*t:ℕ) - ((n:ℝ)-2))*π + (A.shared i j).card * (π-step n) := by
  let f := fun z => if z ∈ verts n then A.diff z else A.cost i z
  let g := fun z => if z ∈ verts n then 0 else A.cost j z
  have hf (z) : 0 ≤ f z := by unfold f; split; exact A.diff_nn hn _; exact A.cost_nn _ _
  have hg (z) : 0 ≤ g z := by unfold g; split; exact le_rfl; exact A.cost_nn _ _
  have hu (z) : f z + g z ≤ A.diff z := by
    unfold f g
    split
    · rw [add_zero]
    next hz =>
      rw [diff,demand,ite_eq_right hz,sub_zero]
      exact A.pair_le (fun e => hc (congrArg A.center e)) z
  have hp (x) : A.base x ≤ f (A.D.f i x) + g (A.D.f j x) +
      (if A.D.f i x ∈ verts n ∧ A.D.f j x ∈ verts n then π-step n else 0) := by
    have hi := hf (A.D.f i x)
    have hj := hg (A.D.f j x)
    by_cases h : A.D.f i x ∈ verts n
    · by_cases h' : A.D.f j x ∈ verts n
      · simp only [f,g,h,h',and_self,↓reduceIte,diff,demand]
        linarith [A.base_le i x]
      · simp only [g,h',↓reduceIte,and_false,A.cost_move]
        linarith
    · simp only [f,h,↓reduceIte,false_and,A.cost_move]
      linarith
  rw [← A.base_sum,← A.diff_sum hn,
    ← nsmul_eq_mul,← Finset.sum_const,shared,Finset.sum_filter]
  apply le_trans (Finset.sum_le_sum (s := A.V) fun x _ => hp x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_le_add_left ((add_le_add (A.transfer i f hf) (A.transfer j g hg)).trans
    (by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun z _ => hu z)) _

include A in
theorem stronger (hn : 3 ≤ n) (hd : ¬ k ∣ 2*n) : n-3 ≤ (k-1)*t := by
  obtain ⟨i,j,h⟩ := A.distinct hn hd
  have hs : ((A.shared i j).card:ℝ) ≤ 2 := by exact_mod_cast A.shared_card (by omega) h
  have hx : ((n:ℝ)-4)*π < ((k*t:ℕ) - (t:ℝ))*π := by
    linarith [A.charge hn h,(sec_step_bounds hn).1,
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (sec_step_bounds hn).2.le)]
  have hl := lt_of_mul_lt_mul_right hx Real.pi_pos.le
  have hz : (n:ℝ) < (k*t:ℕ) + 4 - (t:ℝ) := by linarith
  have hz' : n + t < k*t + 4 := by
    exact_mod_cast (show (n:ℝ) + t < (k*t:ℕ) + 4 by linarith)
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end Diagram
end Poly.Pieces
