module

public import Poly.DirectSixFourierBasic

@[expose] public section

/-! Grouped vanishing in §1 without decomposing the finitely generated
angle group. On a finite product of circles, differences of exponents
along a converging subsequence bring all powers close to 1 at once.
This gives a progression of nonzero Fourier coefficients long enough
for a second Vandermonde argument. -/

noncomputable section
namespace Poly.DirectSix
open Finset Function
open scoped Classical

namespace Fourier
open Filter Topology

variable {m j L : ℕ} {f : Circle → ℂ} {u : Fin m → Circle}

/-- Simultaneous return of a finite collection of rotations. -/
theorem recurrence {I : Type} [Finite I] (a : I → Circle) :
    ∃ d : ℕ → ℕ, (∀ k, 0 < d k) ∧ ∀ i, Tendsto (fun k => (a i:ℂ) ^ d k) atTop (𝓝 1) := by
  obtain ⟨c,φ,hφ,hc⟩ := CompactSpace.tendsto_subseq (fun k : ℕ => a ^ k)
  refine ⟨fun k => φ (k+1) - φ k,fun k => Nat.sub_pos_of_lt (hφ (by omega)),?_⟩
  intro i
  have ht : Tendsto (fun k => a i ^ φ k) atTop (𝓝 (c i)) := (tendsto_pi_nhds.mp hc) i
  have hs := (ht.comp (tendsto_add_atTop_nat 1)).mul ht.inv
  rw [mul_inv_cancel] at hs
  have hp : Tendsto (fun k => a i ^ (φ (k+1) - φ k)) atTop (𝓝 (1 : Circle)) := by
    simp_rw [pow_sub (a i) (hφ.monotone (Nat.le_succ _))]
    exact hs
  have ht' : Tendsto (fun k => ((a i ^ (φ (k+1) - φ k) : Circle):ℂ)) atTop (𝓝 1) :=
    (continuous_subtypeVal.tendsto (1:Circle)).comp hp
  simpa only [Circle.coe_pow] using ht'

/-- m values suffice because at most m distinct phases occur in the
second Vandermonde matrix. -/
theorem progression (m : ℕ) (hs : HasFiniteSupport f) (hj : freq f j ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : Fin m, freq f (j + L * k.val) ≠ 0 := by
  let S := hs.toFinset
  obtain ⟨d,hd,hr⟩ := recurrence (fun z : S => z.val⁻¹)
  have hlim (k : Fin m) :
      Tendsto (fun p => freq f (j + d p * k.val)) atTop (𝓝 (freq f j)) := by
    simp_rw [freq_as_sum hs,pow_add,pow_mul,← mul_assoc]
    apply tendsto_finsetSum
    intro y hy
    have h := (hr ⟨y,hy⟩).pow k.val
    rw [one_pow] at h
    simpa only [mul_one] using
      (tendsto_const_nhds (x := f y * ((y⁻¹:Circle):ℂ)^j)).mul h
  obtain ⟨p,hp⟩ := (eventually_all.mpr (fun k => (hlim k).eventually_ne hj)).exists
  exact ⟨d p,hd p,hp⟩

theorem split_sum (h : ∀ k : Fin m, ∑ i, (u i : ℂ) ^ (j + L * k.val) = 0) :
    ∀ v : Circle, ∑ i ∈ univ.filter (fun i => (u i)^L=v), (u i:ℂ)^j = 0 := by
  let a := fun i => (u i)^L
  let s := univ.image a
  let g := fun v => ∑ i ∈ univ.filter (fun i => a i = v), (u i:ℂ)^j
  have hb : s.card ≤ m := card_image_le.trans (by simp)
  have hs (i) (_ : i ∈ univ) : a i ∈ s := mem_image_of_mem a (mem_univ i)
  have he (k : ℕ) (hk : k < s.card) : ∑ v ∈ s, g v * (v:ℂ)^k = 0 := by
    rw [← h ⟨k,hk.trans_le hb⟩, ← sum_fiberwise_of_maps_to hs]
    refine sum_congr rfl fun v _ => ?_
    unfold g
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.mp hi).2]
    simp only [a,Circle.coe_pow,pow_add,pow_mul]
  intro v
  by_cases hv : v ∈ s
  · exact vandermonde s (fun z => (z:ℂ)) g Circle.coe_injective he v hv
  · refine sum_eq_zero fun i hi => ?_
    exact (hv ((mem_filter.mp hi).2 ▸ hs i (mem_univ _))).elim

end Fourier

/-- Choose the parity forced by the angular kernel, and a positive power
whose every equal-angle class has vanishing j-th power sum. -/
theorem grouped (u : Fin 6 → Circle) (O : Prop) (f : Circle → ℂ)
    (hs : Function.HasFiniteSupport f) (hne : f ≠ 0)
    (hker : ∀ y, ∑ i, f (y*u i) = 0) (ho : O → ∀ y, f (-y) = -f y) :
    ∃ j L : ℕ, (O → Odd j) ∧ 0 < L ∧
      ∀ v : Circle, ∑ i ∈ Finset.univ.filter (fun i => (u i)^L=v), (u i:ℂ)^j = 0 := by
  obtain ⟨j,hj⟩ := Fourier.freq_live hs hne
  obtain ⟨L,hL,hp⟩ := Fourier.progression 6 hs hj
  exact ⟨j,L,fun h => Fourier.freq_odd hj (ho h),hL,
    Fourier.split_sum fun k => Fourier.freq_vanish hs hker (hp k)⟩

end Poly.DirectSix
