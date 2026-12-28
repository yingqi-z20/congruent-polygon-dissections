module
public import Hepta.Catalog84
public import Hepta.Profile84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

noncomputable section
variable {z : ℂ} (hz : IsPrimitiveRoot z 84)
include hz

theorem phase_red (c : Bool) (a j : ℕ) :
    Red z (swapConj c ((z^a)^j)) (phase c a j) := by
  have h : z^83=conj z := by
    rw [← inv_eq_conj (hz.norm'_eq_one (by decide))]
    apply mul_right_cancel₀ (hz.ne_zero (by decide))
    rw [← pow_succ,hz.pow_eq_one,inv_mul_cancel₀ (hz.ne_zero (by decide))]
  have e (n) : Red z (z^n) (wt n) := by
    rw [wt,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,pow_mod_eq prim337.pow_eq_one]
    exact (Red.gen z).pow n
  unfold phase
  cases c
  · simpa [pow_mul] using e (1*a*j)
  simpa [pow_mul,h,map_pow] using e (83*a*j)

namespace Trio
variable (u : Trio)
def total (w : Trio) (z : ℂ) (j : ℕ) := 1+(z^w.a)^j+(z^w.b)^j+(z^w.c)^j

theorem top_red (b : Bool) (j) :
    Red z (swapConj b (u.total z j)) (u.top b j) := by
  rw [top,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have h := (((Red.one z).add (phase_red hz b u.a j)).add (phase_red hz b u.b j)).add
    (phase_red hz b u.c j)
  cases b <;> simpa [total] using h

theorem det_red (j) :
    Red z (u.total z j * conj (u.total z j) - 1) (u.det j) := by
  rw [det,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,show ((336:ℕ):F) = -1 by decide +kernel,
    ← sub_eq_add_neg]
  exact ((top_red hz u false j).mul (top_red hz u true j)).sub (Red.one z)

theorem top_one (h : (z^u.a)^14 + (z^u.b)^14 + (z^u.c)^14 = 0) :
    u.triangle = true := by
  have he : u.total z 14=1 := by rw [total];linear_combination h
  have hr := (top_red hz u false 14).sub (Red.one z)
  have hf : (u.top false 14 : F) - 1 = 0 := by
    by_contra hn
    exact hr.ne hz hn (sub_eq_zero.mpr he)
  rw [triangle,beq_iff_eq]
  exact (ZMod.natCast_eq_natCast_iff _ 1 337).mp (by rw [Nat.cast_one];exact sub_eq_zero.mp hf)

theorem hit {j} (h : u.total z j * conj (u.total z j)=1) : u.det j=0 := by
  have he : (u.det j:F)=0 := by
    by_contra hn
    exact (det_red hz u j).ne hz hn (sub_eq_zero.mpr h)
  have hf := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_zero] at hf
  simpa only [det,Nat.mod_mod] using hf

theorem meeting (h : (z^u.a)^7+(z^u.b)^7=(z^u.c)^7) : u.join = true := by
  have hr := ((phase_red hz false u.a 7).add (phase_red hz false u.b 7)).sub
    (phase_red hz false u.c 7)
  have hf : (phase false u.a 7 : F) + phase false u.b 7 - phase false u.c 7 = 0 := by
    by_contra hn
    exact hr.ne hz hn (sub_eq_zero.mpr h)
  rw [join,beq_iff_eq]
  have ht := (ZMod.natCast_eq_natCast_iff _ _ 337).mp
    (show ((↑(phase false u.a 7 + phase false u.b 7):F) = phase false u.c 7) by
      rw [Nat.cast_add];exact sub_eq_zero.mp hf)
  simpa [Nat.ModEq,phase,wt] using ht

theorem mixed_red (j) (h : Mirror.Frame.bal ((z^u.a)^j+(z^u.b)^j) ((z^u.c)^j)) :
    u.mixed j = true := by
  let b := fun c => 1+phase c u.a j+phase c u.b j
  let d := fun c => 1+phase c u.c j
  have hr (c) : Red z (swapConj c (1+((z^u.a)^j+(z^u.b)^j))) (b c) := by
    have he := ((Red.one z).add (phase_red hz c u.a j)).add (phase_red hz c u.b j)
    cases c <;> simpa [b,add_assoc] using he
  have hs (c) : Red z (swapConj c (1+(z^u.c)^j)) (d c) := by
    have he := (Red.one z).add (phase_red hz c u.c j)
    cases c <;> simpa [d] using he
  rw [mixed,beq_iff_eq]
  apply (ZMod.natCast_eq_natCast_iff _ _ 337).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  by_contra hn
  exact (((hr false).mul (hr true)).sub ((hs false).mul (hs true))).ne hz
    (sub_ne_zero.mpr hn) (sub_eq_zero.mpr (by simpa [Mirror.Frame.bal] using h))

end Trio
end
end Hepta.Q84

