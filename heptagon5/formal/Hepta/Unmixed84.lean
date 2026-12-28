module
public import Hepta.TurnPartner
public import Hepta.Reduce337
public import Hepta.Six84

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Q84

theorem scan84 (hm : F.m=84) (hh : 6<F.h) (x y z : Fin 3)
    (hc : ∀ i, i=x ∨ i=y ∨ i=z) :
    ∃ w : Trio, (F.u x:ℂ) = root 84^w.a ∧ (F.u y:ℂ) = root 84^w.b ∧
      (F.u z:ℂ) = root 84^w.c ∧ w.wide=true ∧ w.check=true := by
  obtain ⟨a,ha⟩ := F.angle84 hm hh x
  obtain ⟨b,hb⟩ := F.angle84 hm hh y
  obtain ⟨c,hc'⟩ := F.angle84 hm hh z
  refine ⟨_,ha,hb,hc',?_,Q84.table a b c⟩
  by_contra hn
  simp [Trio.wide] at hn
  have ht : (root 84^6)^14=1 := by rw [← pow_mul];exact (root_primitive (by decide)).pow_eq_one
  have hu (i) : F.u i^6 = F.u x^6 := by
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_pow,ha]
    rcases hc i with rfl|rfl|rfl
    · rw [ha]
    · rw [hb,pow_right_comm _ _ 6,pow_right_comm (root 84) (2*a.val+1) 6,
        ← pow_mod_eq ht (2*b.val+1),← hn.1,pow_mod_eq ht]
    rw [hc',pow_right_comm _ _ 6,pow_right_comm (root 84) (2*a.val+1) 6,
      ← pow_mod_eq ht (2*c.val+1),← hn.2,pow_mod_eq ht]
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0<6) hh
    (F.flat.mpr fun i => (hu 0).trans (hu i).symm)

theorem uniform84 (hm : F.m=84) (hh : 6<F.h) : F.unified := by
  by_contra hn
  obtain ⟨p⟩ := F.side hn
  obtain ⟨hw,ht⟩ := F.causes84 hm hh
  have hd : F.d=6 := by simp [d,hn]
  have he := F.frequency_period
  rw [hd] at he
  have ha := F.basic
  rw [show F.r=7 by omega] at ha
  obtain ⟨w,hx,hy,hz,hwide,hcheck⟩ := F.scan84 hm hh p.x p.y p.z p.cover
  have hr := root_primitive (by decide : 0<84)
  have hj : w.join=true := Trio.meeting hr w (by rw [← hx,← hy,← hz];exact p.match_iff.mp ha)
  have hmix (j) (hs : F.D.Sing j) : w.mixed j = true :=
    Trio.mixed_red hr w j (by rw [← hx,← hy,← hz];exact p.sing hs)
  rcases ht with ht|ht
  · have h₂ := hmix _ ht.singular
    have h₁₀ := hmix _ (ht.action (by decide : Nat.Coprime 5 42))
    change w.mixed 10=true at h₁₀
    simp [Trio.check,hwide,hj,h₂,h₁₀] at hcheck
  exact hn (F.uniform21 ⟨_,ht⟩)

theorem straight_sum (hf : F.straight) (j) :
    F.component j false = (F.u 0:ℂ)^j + (F.u 1:ℂ)^j + (F.u 2:ℂ)^j ∧
    F.component j true=0 := by
  simp [component,hf _,Fin.sum_univ_three]

theorem known84 (hm : F.m=84) (hh : 6<F.h) (hf : F.straight) :
    ∃ w : Trio, (∀ i, (F.u i:ℂ) = root 84 ^ w.val i) ∧ w.known=true := by
  obtain ⟨w,hx,hy,hz,hwide,hcheck⟩ := F.scan84 hm hh 0 1 2 (by intro i;fin_cases i <;> decide)
  refine ⟨w,fun i => ?_,?_⟩
  · fin_cases i
    exact hx
    exact hy
    exact hz
  obtain ⟨hw,ht⟩ := F.causes84 hm hh
  have hd : F.d=3 := by simp [d,hf.uniform]
  have ha : F.D.agrees 14 := by
    rw [F.agree_grid,r,hd]
    rcases hw with e|e <;> rw [e] <;> decide
  have hr := root_primitive (by decide : 0<84)
  have he := F.eq_parts.mp ha
  rw [(F.straight_sum hf _).1,(F.straight_sum hf _).2,hx,hy,hz] at he
  have hj := Trio.top_one hr w he
  have hd' (j) (hs : F.D.Sing j) : w.det j=0 := by
    apply Trio.hit hr
    have hb := F.singular.mp hs
    rw [(F.straight_sum hf _).1,(F.straight_sum hf _).2,hx,hy,hz] at hb
    simpa [bal,Trio.total,add_assoc] using hb
  rcases ht with ht|ht <;> simp [Trio.check,hwide,hj,hd' _ ht.singular] at hcheck <;>
    exact hcheck.2

end Hepta.Mirror.Frame

