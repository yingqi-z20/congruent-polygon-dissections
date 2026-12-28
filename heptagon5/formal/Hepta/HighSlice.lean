module
public import Hepta.NoThirdTurn

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

instance positiveH : NeZero M.h := ⟨M.F.hpos.ne'⟩

def spin (x : Circle) := g.trans (rotation x).toIsometryEquiv

theorem spin_apply (x : Circle) (z : ℂ) : spin g x z = x * g z := rfl

theorem q_spin (d x : Circle) (b : Bool) : M.q w (spin g d) x b = M.q w g (d*x) b := by
  have he : sample (spin g d) x b = sample g (d*x) b := by
    ext z : 1
    rw [sample_apply,sample_apply,spin_apply,Circle.coe_mul,mul_comm (d:ℂ) (x:ℂ),mul_assoc]
  rw [q,q,he]

def slice (j : ℕ) (b : Bool) :=
  Cycle.fourier (m:=M.h) j (fun x => (M.q w g x.val b:ℂ))

theorem sweep (j : ℕ) (b : Bool) :
    (∑ y : Cycle M.F.m, (y.val:ℂ)^j * M.slice w (spin g y.val) j b) =
      (M.h:ℂ)*M.band w g j b := by
  have hh (x : Cycle M.h) :
      ∑ y : Cycle M.F.m, (y.val:ℂ)^j * ((M.q w g (y.val*x.val) b:ℂ)*(x.val:ℂ)^j) =
        M.band w g j b := by
    let t : Cycle M.F.m := ⟨x.val,M.turns x.property⟩
    unfold band
    change _ = ∑ y : Cycle M.F.m, (M.q w g y.val b:ℂ)*(y.val:ℂ)^j
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight t)]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_mulRight,t,Subgroup.coe_mul,Circle.coe_mul,mul_pow]
    ring
  simp only [slice,Cycle.fourier,LinearMap.coe_mk,AddHom.coe_mk,M.q_spin,mul_sum]
  rw [sum_comm]
  simp_rw [hh]
  simp [Cycle.card]

theorem slice_echo (he : M.echo j) :
    ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), M.slice w g j false ≠ 0 := by
  obtain ⟨p,w,g,hg⟩ := he
  by_contra! hn
  have hs := M.sweep w g j false
  simp only [hn,mul_zero,sum_const_zero] at hs
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr M.F.hpos.ne') hg) hs.symm

end Hepta.Mirror.Hub

