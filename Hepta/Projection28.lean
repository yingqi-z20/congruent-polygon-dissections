module
public import Hepta.TwoSides

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Num
variable {F} {n : ℕ}

namespace Side
variable (p : Side F)

theorem first28 (h : F.Out j 28) (i) (hi : (F.P i).rev = p.b) :
    ((F.u i:ℂ)^j)^7=1 := by
  have he := ((F.D.spike (.inl p.three) F.fit rfl h.singular).resolve_left h.fails28).2
  have ht := (he.resolve_left (fun h' => by rw [h.order] at h';exact (by decide : ¬28∣42) h'.1)).2.1
  have hw := F.D.centered_pow F.centered ht i.succ.succ (by simp [g,hi])
  rw [F.values,← pow_mul,← Circle.coe_pow,← Circle.coe_one,Circle.coe_inj] at hw
  simp only [g,pack_more] at hw
  rw [← pow_mul,← Circle.coe_pow]
  cases hr : (F.P i).rev <;> simp [u,Placement.alignedU,hr,hw]

theorem vanish_real {x z : ℂ} (h : bal x z) (h' : bal x (-z)) (hz : z*conj z=1) : z^4=1 := by
  have he : (1+z)*(1+conj z)=(1+ -z)*(1+conj (-z)) := Eq.trans (Eq.symm h) h'
  rw [map_neg] at he
  have hs : z^2 = -1 := by linear_combination z/2*he - hz
  rw [show 4=2*2 by decide,pow_mul,hs]
  norm_num

theorem reduced28 (h : F.Out j 28) :
    ((F.u p.x:ℂ)^j)^7=1 ∧ ((F.u p.y:ℂ)^j)^7=1 ∧ ((F.u p.z:ℂ)^j)^4=1 := by
  have hx := p.first28 h p.x ((p.split _).1.mpr (.inl rfl))
  have hy := p.first28 h p.y ((p.split _).1.mpr (.inr rfl))
  refine ⟨hx,hy,?_⟩
  have hz : ((F.u p.z:ℂ)^j)^14=-1 := by
    have he : (((F.u p.z:ℂ)^j)^14)^2=1 := by
      rw [← pow_mul,← Circle.coe_pow,← Circle.coe_pow,h.aligned,Circle.coe_one]
    apply (sq_eq_one_iff.mp he).resolve_left
    intro hh
    have ht : ¬ F.m ∣ j*14 := by rw [← at_dvd F.mpos,h.order]; decide
    apply ht
    apply p.period_test
    · rw [pow_mul,show 14=7*2 by decide,pow_mul,hx,one_pow]
    · rw [pow_mul,show 14=7*2 by decide,pow_mul,hy,one_pow]
    rw [pow_mul,hh]
  have eq := p.sing (h.action (by decide : Nat.Coprime 15 28))
  rw [pow_mul,pow_mul (F.u p.y:ℂ),pow_mul (F.u p.z:ℂ),pow_succ _ 14,pow_succ _ 14,
    pow_succ _ 14,hz,show 14=7*2 by decide,pow_mul,pow_mul ((F.u p.y:ℂ)^j),
    hx,hy,one_pow,one_mul,one_mul,neg_one_mul] at eq
  apply vanish_real (p.sing h.singular) eq
  rw [← inv_eq_conj (by rw [norm_pow,Circle.norm_coe,one_pow])]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero _))

end Side
end Hepta.Mirror.Frame

