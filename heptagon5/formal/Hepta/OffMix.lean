module
public import Hepta.OffBand

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


def Form.times (v : Form) (k : ℤ) : Form :=
  ⟨k*v.a,k*v.c,k*v.x,k*v.y,k*v.e,k*v.err⟩

theorem Form.tracks.times {v : Form} {t : Param4} {s : ℝ} (h : v.tracks t s)
    {k : ℤ} (hk : 0≤k) : (v.times k).tracks t (k*s) := by
  have h₀ : 0≤(k:ℝ) := by exact_mod_cast hk
  have hv : (v.times k).val t=k*v.val t := by simp [val,Form.times];ring
  rw [tracks,hv,← mul_sub,abs_mul,abs_of_nonneg h₀]
  simpa only [Form.times,Int.cast_mul] using mul_le_mul_of_nonneg_left h h₀

def Weight.combine (z v : Weight) (k l : ℤ) : Weight :=
  ⟨k*z.a+l*v.a,k*z.c+l*v.c,k*z.p+l*v.p,k*z.e+l*v.e⟩

theorem Weight.combine_fee (u : Segment) (t : Param4) (z v : Weight) (k l : ℤ) :
    fee u (z.combine v k l) t=k*fee u z t + l*fee u v t := by
  simp only [fee,combine,paid,Int.cast_add,Int.cast_mul]
  ring

namespace Enclosure

def combine (z v : Enclosure) (k l : ℤ) : Enclosure :=
  ⟨(z.start.times k).add (v.start.times l),(z.stop.times k).add (v.stop.times l),
    z.cost.combine v.cost k l⟩

variable {u : Segment} {t : Param4} {f g : ℝ → ℝ} {z v : Enclosure} {k l : ℤ}
theorem tracks.combine (hf : z.tracks u t f) (hg : v.tracks u t g)
    (hk : 0≤k) (hl : 0≤l) :
    (z.combine v k l).tracks u t (fun x => k*f x+l*g x) := by
  refine ⟨(hf.1.times hk).add (hg.1.times hl),(hf.2.1.times hk).add (hg.2.1.times hl),
    fun p hp hp' => ?_⟩
  have he (a b) : dev a b p (fun x => k*f x+l*g x) =
      k*dev a b p f + l*dev a b p g := by unfold dev;ring
  rw [he,Enclosure.combine,Weight.combine_fee]
  exact addAbs (mulAbs (abs_of_nonneg (by exact_mod_cast hk : (0:ℝ) ≤ k)).le (hf.2.2 p hp hp'))
    (mulAbs (abs_of_nonneg (by exact_mod_cast hl : (0:ℝ) ≤ l)).le (hg.2.2 p hp hp'))

theorem joint {w : Crate} {x : ℝ} (hf : z.tracks u t f) (hg : v.tracks u t g)
    (hw : w.has t) (hx : u.contains x) (hk : 0≤k) (hl : 0≤l)
    (hc : (z.combine v k l).check u w) : 0 < f x ∨ 0 < g x := by
  have hp := positive (hf.combine hg hk hl) hw hx hc
  by_contra! hn
  exact hp.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hk : (0:ℝ) ≤ k) hn.1)
    (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hl : (0:ℝ) ≤ l) hn.2))

end Enclosure
end Hepta.Offset

