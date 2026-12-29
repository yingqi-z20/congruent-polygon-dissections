module
public import Hepta.PetalAngle
public import Hepta.Junction

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42 Pack

def order (j : Junction) : Fin 5 → Fin 5 := ![0,1,j.a,j.b,j.d]

def align (j : Junction) (w : Run) (i : ℕ) := decide (
    (∀ a b, order j a = order j b → a=b) ∧
    w.pair = ⟨true,0⟩ ∧ w.atIndex j.a = ⟨false,(i+35)%42⟩ ∧
    w.atIndex j.b = ⟨false,(i+7)%42⟩ ∧
    (w.atIndex j.d).rev = j.rev ∧ twist j.rev (w.atIndex j.d).angle % 42 = i)

theorem arrange {L : Layout 7} {z : ℂ} {w : Run} {j : Junction} {i : ℕ}
    (h : Pose L z w) (hq : j.fits L z) (hj : align j w i) :
    Arrangement L 6 (z^7) (z^i) := by
  rw [align,decide_eq_true_eq] at hj
  obtain ⟨hi,hp,ha,hb,hd,ht⟩ := hj
  obtain ⟨c,p,h₁,h₂,h₃⟩ := hq
  let g := (L.f j.d).trans (mirror j.rev)
  have hg (x : ℂ) : g x = (c:ℂ)+p+z^i*x := by
    have hu : swapConj j.rev (z^(w.atIndex j.d).angle) = z^i := by
      rw [← ht,pow_mod_eq h.prim.pow_eq_one]
      cases j.rev <;> simp [twist,invert_pow h.prim]
    have hx (b : Bool) (a t : ℂ) :
        swapConj b (t + a*swapConj b x) = swapConj b t + swapConj b a*x := by
      cases b <;> simp
    rw [show g x = swapConj j.rev (L.f j.d x) by simp [g],h.form,hd,hx,h₃,hu]
  let e := Equiv.ofBijective (order j) (Finite.injective_iff_bijective.mp (show Function.Injective (order j) from
    fun a b => hi a b))
  have h₀ : ∀ x, L.f (e 0) x = x := by
    intro x
    change L.f 0 x = x
    rw [h.form,h.zero]
    change 0+z^0*swapConj false x=x
    simp
  have hP : ∀ x, L.f (e 1) x = conj x := by
    intro x
    change L.f 1 x = _
    rw [h.form,h.one]
    change 0+z^w.pair.angle*swapConj w.pair.rev x=_
    simp [hp]
  refine ⟨⟨by decide,z^7,by rw [norm_pow,h.prim.norm'_eq_one (by decide),one_pow],
    by rw [← pow_mul,show 7*6=42 by decide,h.prim.pow_eq_one],c,g,j.rev,e,h₀,hP,?_,?_,?_⟩,
    rfl,?_⟩
  · intro x
    change L.f j.a x = (c:ℂ)+(z^7)^(6-1)*(g x-c)
    rw [h.form,h₁,ha,pow_mod_eq h.prim.pow_eq_one,pow_add,hg]
    simp only [swapConj_false]
    ring
  · intro x
    change L.f j.b x = (c:ℂ)+z^7*(g x-c)
    rw [h.form,h₂,hb,pow_mod_eq h.prim.pow_eq_one,pow_add,hg]
    simp only [swapConj_false]
    ring
  · intro x
    change L.f j.d x = swapConj j.rev (g x)
    rw [show g x = swapConj j.rev (L.f j.d x) by simp [g]]
    cases j.rev <;> simp
  · intro x
    change g x = g 0+z^i*x
    simp [hg]

end Hepta.Petal
