module
public import Hepta.RailRegular
public import Hepta.HighPrimitive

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

open Rail
variable {d : ℕ} (t : Table)

theorem prim_fixed (hj : Nat.Coprime j M.h) (x : Circle) (hx : x^M.h=1)
    (f : Cycle M.h → ℂ) (hg : Cycle.fourier j f≠0)
    (he : Cycle.fourier j (fun y => f (y*⟨x,hx⟩))=Cycle.fourier j f) : x=1 := by
  rw [Cycle.shift] at he
  have hw : x^j=1 := by
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_one,← inv_eq_one]
    exact mul_right_cancel₀ hg (he.trans (one_mul _).symm)
  exact orderOf_eq_one_iff.mp
    ((hj.of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hw)).eq_one_of_dvd
      (orderOf_dvd_iff_pow_eq_one.mpr hx))

theorem short_track (hr : M.rev=false) (hd : orderOf M.bend=d) (hp : 1<d)
    (ht : Sound d t) : M.h∣3*d := by
  have he : M.bend^M.h=1 := by rw [bend,mul_pow,M.roots.1,M.roots.2.1,one_mul]
  obtain ⟨j,h₀,hj⟩ := M.prim_echo (.inl hr)
  obtain ⟨p,w,g,hg⟩ := M.slice_echo h₀
  let f : Cycle M.h → ℂ := fun y => M.q w g y.val false
  let r : Cycle M.h := ⟨M.bend,he⟩
  let v : Cycle M.h → ℂ := (fun y => f (y*r)) - f
  have hv : Cycle.fourier j v≠0 := by
    unfold v
    rw [map_sub,sub_ne_zero]
    intro hx
    have hh := M.prim_fixed hj _ he f hg hx
    rw [hh,orderOf_one] at hd
    omega
  have ha : (M.a^(3*d))^M.h=1 := by rw [← pow_mul,mul_comm,pow_mul,M.roots.1,one_pow]
  have hw : M.a^(3*d)=1 := by
    apply M.prim_fixed hj _ ha v hv
    congr 1
    funext y
    exact M.difference w g t hr hd (M.paths w g t hr hd (by omega) ht) y.val
  have hb : M.bend^(3*d)=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hd]; exact dvd_mul_left ..)
  rw [bend,mul_pow,hw,one_mul] at hb
  exact M.rel.mpr ⟨hw,hb⟩

end Hepta.Mirror.Hub

