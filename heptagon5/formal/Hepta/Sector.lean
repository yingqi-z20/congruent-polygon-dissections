module
public import Hepta.Corners

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set Finset Filter Topology

theorem sector {q z : ℂ} (hr : (z^2)^7 = 1) (hn : ‖z‖ = 1)
    (ha : 0 < z.re) (hb : z.re < 1) (hy : 0 ≤ z.im*q.im)
    (hc : (conj z*q).re ≤ z.re) (hm : (conj (z^2)*q).re ≤ q.re) : q ∈ frame 7 1 := by
  have h₀ := sq_norm_sub_sq_re z
  rw [hn] at h₀
  have ht : 0 < z.im^2 := by nlinarith
  have hn' : z.im ≠ 0 := fun h => by simp [h] at ht
  let v := (z.im*q.im) / (2*z.re*z.im^2)
  let u := q.re - (z.re^2-z.im^2)*v
  have hv : 0 ≤ v := div_nonneg hy (by positivity)
  have he : q.im = 2*z.re*z.im*v := by
    unfold v
    field_simp
  simp only [pow_two, map_mul, mul_re,mul_im,conj_re,conj_im] at hc hm
  rw [he] at hc hm
  have hm' : 2*z.re^2*v ≤ q.re := by
    apply le_of_mul_le_mul_left _ ht
    linarith [congrArg (fun x => x*q.re) h₀]
  have hu : 0 ≤ u := by
    unfold u
    linarith [mul_nonneg ht.le hv,mul_nonneg (sq_nonneg z.re) hv]
  have huv : u+v ≤ 1 := by
    apply le_of_mul_le_mul_left _ ha
    unfold u
    linarith [congrArg (fun x => x*(z.re*v)) h₀]
  have hq : q = u • (1:ℂ)+v • z^2 := by
    apply Complex.ext
    · simp only [pow_two,mul_re,add_re,smul_re,smul_eq_mul,one_re]
      unfold u
      ring
    · simp only [pow_two,mul_im,add_im,smul_im,smul_eq_mul,one_im]
      linarith
  exact hq.symm ▸ frame_triangle hr hu hv huv

namespace Compass
variable {ρ : ℂ} (h : Compass ρ)
include h

theorem enclose {p : ℂ} (hc : ∀ j : Fin 7, (ρ^(6*j.val+3)*p).re ≤ (ρ^3).re) :
    p ∈ frame 7 1 := by
  have hper (j : ℕ) : ρ^(6*(j%7)) = ρ^(6*j) := by
    rw [pow_mul,pow_mul,pow_mod_eq h.seventh.pow_eq_one]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range 7)
    (fun i => (ρ^(6*i)*p).re) (by simp)
  let q := ρ^(6*j)*p
  have hm (i : ℕ) : (ρ^(6*i)*q).re ≤ q.re := by
    have ht := hj ((i+j)%7) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [hper,mul_add,pow_add,mul_assoc] at ht
    exact ht
  have hd (i : ℕ) : (ρ^(6*i+3)*q).re ≤ (ρ^3).re := by
    have ht := hc ⟨(i+j)%7,Nat.mod_lt _ (by decide)⟩
    dsimp only at ht
    rw [pow_add,hper,← pow_add,show 6*(i+j)+3=6*i+3+6*j by omega,pow_add _ _ (6*j),mul_assoc] at ht
    exact ht
  have h₁ : ((ρ^3)^2)^7=1 := by rw [← pow_mul ρ]; exact h.seventh.pow_eq_one
  have h₂ : conj ((ρ^3)^2)=ρ^(6*6) := by rw [← pow_mul,h.reverse (6*6) (3*2) rfl]
  apply (spin_frame (h.corner j)).mp
  by_cases hy : 0 ≤ (ρ^3).im*q.im
  · apply sector h₁ (h.un 3) h.halfbounds.1 h.halfbounds.2 hy
    · rw [← h.reverse 39 3 rfl]; exact hd 6
    · rw [h₂]; exact hm 6
  · apply sector (z := conj (ρ^3))
    · rw [← map_pow,← map_pow,h₁,map_one]
    · rw [norm_conj]; exact h.un 3
    · exact h.halfbounds.1
    · exact h.halfbounds.2
    · rw [conj_im]; linarith
    · rw [conj_conj,conj_re]; exact hd 0
    · rw [← map_pow,conj_conj,← pow_mul]; exact hm 1

theorem inside {p : ℂ} (hc : ∀ j : Fin 7, (ρ^(6*j.val+3)*p).re < (ρ^3).re) :
    p ∈ interior (frame 7 1) := by
  have hh : ∀ᶠ x in 𝓝 p, ∀ j : Fin 7, (ρ^(6*j.val+3)*x).re < (ρ^3).re := by
    rw [eventually_all]
    intro j
    exact (show Continuous (fun x : ℂ => (ρ^(6*j.val+3)*x).re) by fun_prop).continuousAt
      (gt_mem_nhds (hc j))
  exact mem_interior_iff_mem_nhds.mpr (hh.mono fun _ hx => h.enclose fun i => (hx i).le)

end Compass
end Hepta.Q42

