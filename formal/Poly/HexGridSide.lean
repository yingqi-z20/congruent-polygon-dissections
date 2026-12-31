module

public import Poly.HexGridBoundary

@[expose] public section

/-! A residue-class obstruction on the bottom side. With any choice of
origins the endpoints of a horizontal unit edge have the same weight.
Thus the two ends of the bottom side must be an integral distance apart. -/

noncomputable section
namespace Poly.HexRigid
open Hepta Set Complex Function HexPlane

private def trace (a z : ℂ) : ℤ := bit (∃ k : ℤ, z = a + (k:ℂ))

private theorem trace_period (a z : ℂ) : trace a (z+1) = trace a z := by
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k-1,?_⟩
    push_cast
    linear_combination h
  · rintro ⟨k,rfl⟩
    exact ⟨k+1,by push_cast; ring⟩

private theorem trace_neg (a z : ℂ) : trace a (z + -1) = trace a z := by
  simpa only [add_assoc, neg_add_cancel, add_zero] using (trace_period a (z + -1)).symm

private theorem trace_end (a b : ℂ) :
    HasFiniteSupport (fun z => bit (z = b) * trace a z) ∧
    (∑ᶠ z, bit (z = b) * trace a z) = trace a b := by
  have zero (z : ℂ) (h : z ≠ b) : bit (z = b) * trace a z = 0 := by rw [bit_false h, zero_mul]
  constructor
  · exact (finite_singleton b).subset fun z h => by_contra fun hn => h (zero z hn)
  · rw [finsum_eq_single _ b zero, bit_true rfl, one_mul]

private theorem triangle_trace {e : Edge} (hu : ‖e.2‖ = 1) (a : ℂ) :
    (∑ᶠ z, tip (tri e) z 1 * trace a z) = 0 := by
  by_cases h : ∃ z, tip (tri e) z 1 ≠ 0
  · obtain ⟨z,hz⟩ := h
    obtain ⟨f,_,hd,he⟩ := tip_resolve hu norm_one hz
    simp only [he, sub_mul]
    rw [finsum_sub_distrib (trace_end _ _).1 (trace_end _ _).1,
      (trace_end _ _).2, (trace_end _ _).2, sub_eq_zero]
    rcases hd with h|h
    · rw [h, trace_period]
    · rw [h, trace_neg]
  · push Not at h
    simp [h]

variable {s : ℝ}

private theorem trace_upper (hs : 0 < s) (z : ℂ) (hz : z.im = ω.im) :
    trace ((s:ℂ)*(-ω)) ((s:ℂ)*z) = 0 := by
  apply bit_false
  rintro ⟨k,h⟩
  have he := congrArg Complex.im h
  simp [mul_im, hz] at he
  have h₀ : 0 < s * ω.im := mul_pos hs (sec_root_im_pos (by decide))
  linarith

private theorem hex_trace (hs : 0 < s) :
    (∑ᶠ z, tip (H s) z 1 * trace ((s:ℂ)*(-ω)) z) =
      trace ((s:ℂ)*(-ω)) ((s:ℂ)*(1-ω)) - 1 := by
  let a := (s:ℂ)*(-ω)
  have h₀ : trace a a = 1 := bit_true ⟨0,by simp⟩
  have h₁ : trace a ((s:ℂ)*(ω-1)) = 0 := trace_upper hs _ (by simp)
  have h₂ : trace a ((s:ℂ)*ω) = 0 := trace_upper hs _ rfl
  simp only [hex_horizontal hs, add_mul, sub_mul]
  rw [finsum_add_distrib ((trace_end _ _).1.fun_sub (trace_end _ _).1)
        ((trace_end _ _).1.fun_sub (trace_end _ _).1),
      finsum_sub_distrib (trace_end _ _).1 (trace_end _ _).1,
      finsum_sub_distrib (trace_end _ _).1 (trace_end _ _).1]
  simp only [(trace_end _ _).2]
  rw [h₀, h₁, h₂]
  ring

/-- The side length of a regular hexagon tiled by finitely many arbitrarily
oriented equilateral unit triangles is an integer. -/
theorem side_nat {ι : Type*} [Fintype ι] (hs : 0 < s) (F : ι → Edge)
    (hu : ∀ i, ‖(F i).2‖ = 1) (h : Tiling (H s) (fun i => tri (F i))) :
    ∃ n : ℕ, s = (n:ℝ) := by
  have hp (i) := region_cell (tri_cell (hu i))
  let a := (s:ℂ)*(-ω)
  have he : (∑ᶠ z, tip (H s) z 1 * trace a z) = 0 := by
    have htip (z : ℂ) := sum_tip _ hp h.apart h.cover z (one_ne_zero : (1:ℂ) ≠ 0)
    simp only [← htip, Finset.sum_mul]
    rw [finsum_sum_comm Finset.univ (fun z i => tip (tri (F i)) z 1 * trace a z)
      (fun i _ => ((hp i).finite_tip one_ne_zero).mul_left (trace a))]
    exact Finset.sum_eq_zero (fun i _ => triangle_trace (hu i) _)
  unfold a at he
  rw [hex_trace hs, sub_eq_zero] at he
  have hv : ∃ k : ℤ, (s:ℂ)*(1-ω) = (s:ℂ)*(-ω) + (k:ℂ) := by
    by_contra hn
    exact zero_ne_one ((bit_false hn).symm.trans he)
  obtain ⟨k,hk⟩ := hv
  have heq : (s:ℂ) = k := by linear_combination hk
  have hr : s = (k:ℝ) := by exact_mod_cast heq
  have hkn : 0 < k := by exact_mod_cast (hs.trans_eq hr)
  exact ⟨k.toNat, by rw [hr]; exact_mod_cast (Int.toNat_of_nonneg hkn.le).symm⟩

end Poly.HexRigid
