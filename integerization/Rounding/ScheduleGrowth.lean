module

public import Rounding.Growth
public import Rounding.Scale
public import Rounding.ScheduleDegrees

@[expose] public section

/-! Polynomial bounds for the sizes of the core, the window, its outer
layer and the distance estimate, with the same base n throughout. -/

noncomputable section
namespace Rounding.Growth
open Filter

variable {d k b m l : ℕ}

theorem Bound.div_natpow {p : ℤ} {f : ℕ → ℝ} (h : Bound f p) (k : ℕ) :
    Bound (fun n => f n / ((n^k : ℕ) : ℝ)) (p-k) := by
  simpa only [Nat.cast_pow] using h.div_pow k

theorem natpow (k : ℕ) : Bound (fun n => ((n^k : ℕ) : ℝ)) k := by
  simpa only [Nat.cast_pow] using Bound.monomial k

theorem core_bound (B k : ℕ) : Bound (fun n => (core B (n^k) : ℝ)) k := by
  simpa only [core,Nat.cast_mul,Nat.cast_ofNat] using
    (natpow k).const_mul (2*(B:ℝ))

theorem volume {r : ℕ → ℕ} (d : ℕ) (h : Bound (fun n => (r n : ℝ)) k) :
    Bound (fun n => (vol d (r n) : ℝ)) ((d*k : ℕ) : ℤ) := by
  have hh := ((h.const_mul 2).add_const 1 (by omega)).pow d
  simpa only [vol,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    mul_comm (k:ℤ)] using hh

theorem volume_bound (d k : ℕ) :
    Bound (fun n => (vol d (n^k) : ℝ)) ((d*k : ℕ) : ℤ) :=
  volume (r := fun n => n^k) d (natpow k)

theorem volume_lower (d k n : ℕ) :
    (n:ℝ)^(d*k) ≤ (vol d (n^k) : ℝ) := by
  have h : n^(d*k) ≤ vol d (n^k) := by
    rw [mul_comm d k,pow_mul,vol]
    exact Nat.pow_le_pow_left (by omega) _
  exact_mod_cast h

theorem window_radius (h : Degrees d k b m l) (B : ℕ) :
    Bound (fun n => ((core B (n^k)+n^(m+3) : ℕ) : ℝ)) k := by
  have hv := (core_bound B k).add ((natpow (m+3)).mono (by exact_mod_cast h.width.le))
  simpa only [Nat.cast_add] using hv

theorem window_bound (h : Degrees d k b m l) (B : ℕ) :
    Bound (fun n => (windowCount d B (n^k) (n^(m+3)) : ℝ)) ((d*k : ℕ) : ℤ) := by
  have hv := volume d (window_radius h B)
  simpa only [windowCount,Nat.cast_mul] using hv.mul_const ((B^2 : ℕ) : ℝ)

theorem fringe_bound (h : Degrees d k b m l) (B : ℕ) :
    Bound (fun n => (fringeCount d B (n^k) (n^(m+3)) : ℝ))
      (((d-1)*k + (m+3) : ℕ) : ℤ) := by
  have hw := (((natpow (m+3)).add_const (B:ℝ) (by omega)).const_mul 2).const_mul
    ((B:ℝ)^2*d)
  have hv := volume (d-1) (window_radius h B)
  have hh := hw.mul hv
  rw [add_comm ((m+3 : ℕ) : ℤ)] at hh
  simpa only [fringeCount,vol,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one] using hh

theorem expansion_bound (d B k : ℕ) :
    Bound (fun n => expansionK d B (n^k)) k := by
  exact (((core_bound B k).const_mul 2).add_const 1 (by omega)).const_mul _

theorem distance_block (d B k : ℕ) (ε : ℝ) :
    Bound (fun n => (distanceBlock (expansionK d B (n^k)) B (2*(B:ℝ)) (ε/2) : ℝ)) k := by
  have hv := ((((expansion_bound d B k).const_mul 2).mul_const B).mul_const
    (2*(B:ℝ))).div_const (ε/2)
  simpa only [distanceBlock,Nat.cast_add,Nat.cast_one] using
    (hv.ceil (by omega)).add_const 1 (by omega)

theorem distance_bound (d B k : ℕ) (ε : ℝ) :
    Bound (fun n => (diameterD d B (n^k) n ε : ℝ)) ((k:ℤ)+1) := by
  have hv := (distance_block d B k ε).mul Bound.linear
  simpa only [diameterD,distanceBound,Nat.cast_add,Nat.cast_mul] using hv.add hv

end Rounding.Growth
