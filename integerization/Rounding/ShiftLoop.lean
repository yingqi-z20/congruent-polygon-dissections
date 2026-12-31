module

public import Rounding.Transit
import Rounding.AverageShift

@[expose] public section

/-! Translate all endpoints together. The boundary of an individual quadrilateral
vanishes. Summed with the original flow, the two connector terms cancel by
conservation. Only the edges whose translated sources are near the tested edge
can contribute to congestion. -/

noncomputable section
namespace Rounding.Graph.Shift
open scoped Classical

variable {V E : Type} {d B C D : ℕ} {M : ℝ} {G : Graph V E}
variable {s S : Finset E} {π : V → Grid d} {z : E → ℝ}
variable {P Q : V → V} {A F : E → E → ℝ} {K : V → E → ℝ}

/-- The bottom edge, the connector at its end, the reversed top edge,
and the reversed connector at the start. -/
def quad (G : Graph V E) (z : E → ℝ) (A F : E → E → ℝ) (K : V → E → ℝ)
    (e a : E) : ℝ :=
  z e * ((A e a + K (G.dst e) a) - (F e a + K (G.src e) a))

theorem quad_bal {e : E}
    (hA : G.Chain S (A e) (P (G.src e)) (P (G.dst e)))
    (hF : G.Chain S (F e) (Q (G.src e)) (Q (G.dst e)))
    (hs : G.Chain S (K (G.src e)) (P (G.src e)) (Q (G.src e)))
    (ht : G.Chain S (K (G.dst e)) (P (G.dst e)) (Q (G.dst e))) :
    G.Bal S (quad G z A F K e) := by
  intro p
  simp only [quad, mul_assoc, sub_mul, add_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hA p, hF p, hs p, ht p]
  ring

theorem sum_quad (hz : G.Bal s z) (a : E) :
    ∑ e ∈ s, quad G z A F K e a =
      (∑ e ∈ s, z e * A e a) - ∑ e ∈ s, z e * F e a := by
  have h := hz (fun v => K v a)
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  simp only [quad, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

theorem quad_abs {e a : E}
    (hz : |z e| ≤ M) (ha : |A e a| ≤ (D : ℝ)) (hf : |F e a| ≤ (D : ℝ))
    (hs : |K (G.src e) a| ≤ (D : ℝ)) (ht : |K (G.dst e) a| ≤ (D : ℝ)) :
    |quad G z A F K e a| ≤ M * (4 * D) := by
  rw [quad, abs_mul]
  refine mul_le_mul hz ?_ (abs_nonneg _) ((abs_nonneg _).trans hz)
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  linarith

theorem quad_loc {e a : E} {x : Grid d}
    (ha : A e a ≠ 0 → π (G.src a) ∈ box x D)
    (hf : F e a ≠ 0 → π (G.src a) ∈ box x D)
    (hs : K (G.src e) a ≠ 0 → π (G.src a) ∈ box x D)
    (ht : K (G.dst e) a ≠ 0 → π (G.src a) ∈ box x D)
    (hne : quad G z A F K e a ≠ 0) : π (G.src a) ∈ box x D := by
  by_contra h
  exact hne (by simp [quad, not_ne_iff.mp (mt ha h), not_ne_iff.mp (mt hf h),
    not_ne_iff.mp (mt hs h), not_ne_iff.mp (mt ht h)])

theorem charge_le {f : E → Grid d} {w : E → ℝ} {x t : Grid d}
    (hf : ∀ y, (s.filter (fun e => f e = y)).card ≤ B^2) (hm : 0 ≤ M)
    (hw : ∀ e ∈ s, |w e| ≤ M)
    (hnear : ∀ e ∈ s, w e ≠ 0 → x ∈ box (f e + t) D) :
    ∑ e ∈ s, |w e| ≤ ((vol d D * B^2 : ℕ) : ℝ) * M := by
  let I := s.filter (fun e => f e ∈ box (x-t) D)
  have h0 : ∀ e ∈ s, e ∉ I → |w e| = 0 := by
    intro e he hi
    apply abs_eq_zero.mpr
    by_contra h
    apply hi
    refine Finset.mem_filter.mpr ⟨he, mem_box.mpr ?_⟩
    intro i
    have h' := mem_box.mp (hnear e he h) i
    rw [Pi.add_apply, abs_le] at h'
    rw [Pi.sub_apply, abs_le]
    omega
  rw [← Finset.sum_subset (show I ⊆ s from Finset.filter_subset ..) h0]
  refine (Finset.sum_le_card_nsmul I _ M (fun e he => hw e (Finset.mem_filter.mp he).1)).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hm
  simpa only [I, card_box, vol] using card_over_sites hf (box (x-t) D)

theorem box_extend {x y u : Grid d} (hy : y ∈ box x B) (hu : u ∈ box y C)
    (hle : C+B ≤ D) : u ∈ box x D := by
  apply mem_box.mpr
  intro i
  have hy' := abs_le.mp (mem_box.mp hy i)
  have hu' := abs_le.mp (mem_box.mp hu i)
  rw [abs_le]
  omega

theorem box_add {x y : Grid d} (hy : y ∈ box x B) (t : Grid d) :
    y + t ∈ box (x+t) B := by
  simpa only [mem_box, Pi.add_apply, add_sub_add_right_eq_sub] using hy

theorem near_extend {x y : Grid d} {w : E → ℝ}
    (hw : G.Near S π y C w) (hy : y ∈ box x B) (hle : C+B ≤ D) :
    G.Near S π x D w := by
  intro a ha
  have hcd : C ≤ D := by omega
  exact ⟨(hw a ha).1.trans (Nat.cast_le.mpr hcd),
    fun h => box_extend hy ((hw a ha).2 h) hle⟩

theorem self_box (x : Grid d) (B : ℕ) : x ∈ box x B := by simp

theorem diameter {x y u : Grid d} (hy : y ∈ box x D) (hu : u ∈ box x D) :
    u ∈ box y (2*D) := by
  apply mem_box.mpr
  intro i
  have hy' := abs_le.mp (mem_box.mp hy i)
  have hu' := abs_le.mp (mem_box.mp hu i)
  rw [abs_le]
  omega

def single (e a : E) : ℝ := if a = e then 1 else 0

theorem single_chain {e : E} (he : e ∈ S) :
    G.Chain S (single e) (G.src e) (G.dst e) := by
  intro p
  rw [Finset.sum_eq_single_of_mem e he]
  · simp [single]
  · intro a _ ha
    simp [single, ha]

theorem single_near (hD : 1 ≤ D) (e : E) :
    G.Near S π (π (G.src e)) D (single e) := by
  intro a _
  by_cases ha : a = e
  · subst a
    simpa [single] using (Nat.cast_le (α := ℝ)).mpr hD
  · simp [single, ha]

theorem single_sum (a : E) :
    ∑ e ∈ s, z e * single e a = if a ∈ s then z a else 0 := by
  simp only [single, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

theorem box_pair {x y : Grid d} (hx : x ∈ box 0 B) (hy : y ∈ box 0 C) :
    x + y ∈ box (0 : Grid d) (B+C) := by
  apply mem_box.mpr
  intro i
  have hx' := abs_le.mp (mem_box.mp hx i)
  have hy' := abs_le.mp (mem_box.mp hy i)
  simp only [Pi.add_apply, Pi.zero_apply, abs_le] at hx' hy' ⊢
  omega

/-- The connector is available for all neighbours in the sup norm, so the
coordinates can move in parallel. Clipping at radius n costs one step. -/
theorem predecessor {t : Grid d} (ht : t ∈ box 0 (B+1)) :
    ∃ u ∈ box (0 : Grid d) B, t ∈ box u 1 := by
  refine ⟨fun i => max (-(B : ℤ)) (min B (t i)), ?_, ?_⟩
  · apply mem_box.mpr
    intro i
    rw [Pi.zero_apply, sub_zero, abs_le]
    omega
  · apply mem_box.mpr
    intro i
    have hi := abs_le.mp (mem_box.mp ht i)
    rw [Pi.zero_apply, sub_zero] at hi
    rw [abs_le]
    omega

/-- Choose a connector once per vertex. The values outside the window are
irrelevant, since the conservation identity tests arbitrary potentials. -/
theorem connectors {N : ℕ} {t : Grid d}
    (h : ∀ x, π x ∈ box (0 : Grid d) N →
      ∃ w, G.Chain S w (P x) (Q x) ∧ G.Near S π (π x+t) C w) :
    ∃ K : V → E → ℝ, ∀ x, π x ∈ box (0 : Grid d) N →
      G.Chain S (K x) (P x) (Q x) ∧ G.Near S π (π x+t) C (K x) := by
  refine ⟨fun x => if hx : π x ∈ box (0 : Grid d) N then (h x hx).choose else 0, ?_⟩
  intro x hx
  simp only [dite_eq_left hx]
  exact (h x hx).choose_spec

end Rounding.Graph.Shift
