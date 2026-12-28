module
public import Hepta.OffPotential

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal Finset Filter


theorem CompactCharge.add_right {f : ℂ → ℤ} (hf : CompactCharge f) (w : ℂ) :
    CompactCharge (fun z => f (z+w)) := by
  obtain ⟨R,hR⟩ := hf
  refine ⟨R+‖w‖,fun z hz => ?_⟩
  have hh := (norm_sub_le (z+w) w).trans (add_le_add_left (hR _ hz) _)
  rwa [add_sub_cancel_right] at hh

def Strip (p : ℂ → ℤ) := ∃ R : ℝ, ∀ z, p z≠0 → |z.re| ≤ R

/-- Integrate a divergence-free charge on a triangular lattice in the
    vertical direction. Only the two strips transverse to it will be used. -/
theorem potential {v w u : ℂ → ℤ} {a b c : ℂ} (hv : CompactCharge v) (hw : CompactCharge w)
    (hn : c ≠ b) (he : c.re=b.re)
    (hs : ∀ z, v z+w z+u z=0)
    (ht : ∀ z, v (z+a)+w (z+b)+u (z+c)=0) :
    ∃ p : ℂ → ℤ, Strip p ∧
    (∀ z, v z=p (z+b)-p (z+c)) ∧
    (∀ z, w z=p (z+c)-p (z+a)) ∧
    (∀ z, u z=p (z+a)-p (z+b)) := by
  let f := fun z => v (z+-b)
  let g := fun z => w (z+-c)
  have hf : CompactCharge f := hv.add_right _
  have hg : CompactCharge g := hw.add_right _
  have hd := sub_ne_zero.mpr hn
  let p := ray f (c-b)
  have hc (z) : f z - f (z+(a-c)) = g z - g (z+(c-b)) := by
    have h₀ := hs (z+-b)
    have h₁ := ht (z-b-c)
    unfold f g
    rw [show z-b-c+a=z+(a-c)+-b by ring,show z-b-c+b=z+-c by ring,
        show z-b-c+c=z+-b by ring] at h₁
    rw [show z+(c-b)+-c=z+-b by ring]
    omega
  have ha (z) : v z=p (z+b)-p (z+c) := by
    have hh := hf.diff hd (z+b)
    rw [show z+b+(c-b)=z+c by ring] at hh
    simpa [f] using hh.symm
  have hb (z) : w z=p (z+c)-p (z+a) := by
    have hh := hf.transverse hg hd hc (z+c)
    rw [show z+c+(a-c)=z+a by ring] at hh
    simpa [g] using hh.symm
  exact ⟨p,hf.strip (by rw [sub_re,he,sub_self]),ha,hb,
    fun z => by have := hs z;rw [ha,hb] at this;omega⟩

variable {p : ℂ → ℤ} {z t : ℂ}

theorem Strip.jump (hp : Strip p) (hz : p z≠0) (ht : t.re≠0) :
    ∃ n : ℕ, p (z+(n:ℂ)*t) ≠ p (z+(n:ℂ)*t+t) := by
  by_contra! h
  have he (n : ℕ) : p (z+(n:ℂ)*t)=p z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show z+((n+1:ℕ):ℂ)*t=z+(n:ℂ)*t+t by push_cast;ring,← h,ih]
  obtain ⟨R,hr⟩ := hp
  obtain ⟨k,hk⟩ := exists_nat_gt ((R+|z.re|)/|t.re|)
  have h₁ := hr (z+(k:ℂ)*t) (by rw [he]; exact hz)
  simp only [add_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at h₁
  have h₂ := abs_sub ((z.re+(k:ℝ)*t.re)) z.re
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h₂
  linarith only [h₁,h₂,(div_lt_iff₀ (abs_pos.mpr ht)).mp hk]

end Hepta.Offset
