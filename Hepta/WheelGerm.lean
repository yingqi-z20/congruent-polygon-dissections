module
public import Hepta.WheelCoset

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}

open Finset Filter MeasureTheory
variable {L : Layout 7} {p : ℂ} (w : Germ L p) (g : Iso)

def holdsAt (t : ℂ) (d : Circle) :=
  ∀ᶠ z in (w.U : Filter ℂ), t+d*g z ∈ frame 7 1

def Wheel (t : ℂ) (n : ℕ) :=
  ∀ d : Circle, d^n=1 → holdsAt w g t d

theorem holds_closed {t : ℂ} {d : Circle} (hh : holdsAt w g t d) :
    t+d*g p ∈ frame 7 1 := by
  have he : IsClosed (frame 7 1) := by
    rw [← L.cover]
    exact isClosed_iUnion_of_finite fun i => (L.region i).closed
  have hc : Continuous (fun z => t+d*g z) := continuous_const.add
    (continuous_const.mul g.continuous)
  exact he.mem_of_tendsto (hc.continuousAt.mono_left w.near) hh

theorem fresh : ∀ᶠ z in (w.U : Filter ℂ), g z ≠ 0 := by
  have he : ∀ᵐ z : ℂ ∂volume, z ≠ g.symm 0 := by
    rw [ae_iff]
    simp
  filter_upwards [he.filter_mono w.area] with z hz
  exact fun h => hz (g.injective (h.trans (g.apply_symm_apply 0).symm))

variable {w g} {n : ℕ} {t : ℂ}

theorem Wheel.nonzero (hh : Wheel w g t n) (hn : 1<n)
    (hp : (t+g p)^7=1) : g p ≠ 0 := by
  let : NeZero n := ⟨by omega⟩
  intro he
  rw [he,add_zero] at hp
  have ht : ∀ᶠ y in (w.U : Filter ℂ), ∀ d : Cycle n, t+d.val*g y ∈ frame 7 1 :=
    eventually_all.mpr fun d => hh d.val d.property
  obtain ⟨z,hz,he⟩ := (ht.and (fresh w g)).exists
  have hu : ‖t‖=1 := crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) (hp.trans (one_pow _).symm)
  have hx (i : Cycle n) : (((i.val:ℂ)*(g z*conj t))^1).re < 0 := by
    have hb := frame_disk (hz i)
    have ha : normSq (t+i.val*g z) ≤ 1 := by
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg (t+i.val*g z)]
    rw [add_comm,normSq_add,map_mul,← Complex.sq_norm t,hu,← Complex.sq_norm (i.val:ℂ),
      Circle.norm_coe] at ha
    rw [pow_one,← mul_assoc]
    linarith only [ha,normSq_pos.mpr he]
  have h := sum_neg (s:=(univ : Finset (Cycle n))) (fun i _ => hx i) univ_nonempty
  rw [cycle_re (by decide) hn] at h
  exact lt_irrefl _ h

end Hepta.Q42

