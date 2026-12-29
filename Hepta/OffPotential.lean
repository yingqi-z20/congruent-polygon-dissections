module
public import Hepta.OffBalance

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal Finset Filter


def CompactCharge (f : ℂ → ℤ) := ∃ R : ℝ, ∀ z, f z ≠ 0 → ‖z‖ ≤ R

def ray (f : ℂ → ℤ) (a z : ℂ) := ∑' n : ℕ, f (z+(n:ℂ)*a)

variable {f g : ℂ → ℤ} {a b : ℂ}

theorem escape {a : ℂ} (ha : a ≠ 0) (z : ℂ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, R < ‖z+(n:ℂ)*a‖ := by
  obtain ⟨k,h⟩ := exists_nat_gt ((R+‖z‖)/‖a‖)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hx := (div_lt_iff₀ (norm_pos_iff.mpr ha)).mp
    (lt_of_lt_of_le h (show (k:ℝ) ≤ n by exact_mod_cast hn))
  have ht := norm_sub_le (z+(n:ℂ)*a) z
  rw [add_sub_cancel_left,norm_mul,norm_natCast] at ht
  linarith

theorem CompactCharge.vanish (hf : CompactCharge f) (ha : a ≠ 0) (z : ℂ) :
    ∀ᶠ n : ℕ in atTop, f (z+(n:ℂ)*a)=0 := by
  obtain ⟨r,hr⟩ := hf
  filter_upwards [escape ha z r] with n hn
  exact of_not_not fun he => hn.not_ge (hr _ he)

theorem CompactCharge.sum (hf : CompactCharge f) (ha : a ≠ 0) (z : ℂ) :
    Summable (fun n : ℕ => f (z+(n:ℂ)*a)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hf.vanish ha z)
  apply summable_of_ne_finset_zero (s:=range n)
  intro i hi
  exact hn _ (not_lt.mp (mt mem_range.mpr hi))

theorem CompactCharge.diff (hf : CompactCharge f) (ha : a ≠ 0) (z : ℂ) :
    ray f a z - ray f a (z+a) = f z := by
  unfold ray
  rw [(hf.sum ha z).tsum_eq_zero_add,Nat.cast_zero,zero_mul,add_zero]
  have he (i : ℕ) : z+((i+1:ℕ):ℂ)*a=z+a+(i:ℂ)*a := by push_cast;ring
  simp only [he,add_sub_cancel_right]

theorem CompactCharge.transverse (hf : CompactCharge f) (hg : CompactCharge g)
    (ha : a≠0) (hc : ∀ z, f z - f (z+b) = g z - g (z+a)) (z : ℂ) :
    ray f a z - ray f a (z+b) = g z := by
  rw [← hg.diff ha z]
  unfold ray
  rw [← (hf.sum ha z).tsum_sub (hf.sum ha (z+b)),
      ← (hg.sum ha z).tsum_sub (hg.sum ha (z+a))]
  apply tsum_congr
  intro i
  rw [add_right_comm z b,add_right_comm z a,hc]

theorem CompactCharge.strip (hf : CompactCharge f) (ha : a.re=0) :
    ∃ R : ℝ, ∀ z, ray f a z ≠ 0 → |z.re| ≤ R := by
  obtain ⟨R,hr⟩ := hf
  refine ⟨R,fun z hz => ?_⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, f (z+(n:ℂ)*a)≠0 := by
    by_contra! he
    exact hz (by simp [ray,he])
  have h := (abs_re_le_norm _).trans (hr _ hn)
  simpa [ha] using h

end Hepta.Offset
