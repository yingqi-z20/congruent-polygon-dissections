module
public import Hepta.ProgressSix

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

open Q42 Filter
variable (hap : M.a*M.b=1)

theorem of_primitive {n : ℕ} (hn : 0<n) {a d : Circle} (ha : IsPrimitiveRoot a n)
    (hd : d^n=1) : ∃ j : ℕ, j<n ∧ a^j=d := by
  let : NeZero n := ⟨hn.ne'⟩
  have he : IsPrimitiveRoot (a:ℂ) n :=
    ha.map_of_injective (f:=Circle.coeHom) Circle.coe_injective
  obtain ⟨j,hj,h⟩ := he.eq_pow_of_pow_eq_one (show (d:ℂ)^n=1 by
    rw [← Circle.coe_pow,hd,Circle.coe_one])
  exact ⟨j,hj,Circle.ext (by rw [Circle.coe_pow,h])⟩

theorem at_occ (d : Circle) (he : M.occ w g d=1) : holdsAt w g M.c d := by
  have hf := M.full w g d
  have hu : M.lamp w g d ≠ 0 := by omega
  have h : w.mother (M.place g d false) := by simpa [lamp,inside] using hu
  simpa only [holdsAt,Germ.mother,place_apply,swapConj_false] using h

theorem at_top (d : Circle) (he : M.q w g d false=1) :
    holdsAt w (spin g M.u) M.t d := by
  have hw : w.piece (sample g d false) := by simpa [q,present] using he
  filter_upwards [hw] with z hz
  have h := M.along 0 hz
  rw [M.single,sample_apply,swapConj_false,mul_left_comm] at h
  exact h

theorem at_bot (d : Circle) (he : M.q w g d true=1) :
    M.t+(M.u:ℂ)*conj ((d:ℂ)*g p) ∈ Hepta.frame 7 1 := by
  have h := M.along 0 (M.carries w g d true (by omega))
  rwa [M.single,swapConj_true] at h

include hap

theorem inner_wheel (h₀ : M.lit w g 0) {a : Circle} (ha : a^M.h=1) :
    Wheel w (spin g a) M.c M.h := by
  intro d hd
  obtain ⟨j,_,he⟩ := of_primitive M.F.hpos (M.generator hap)
    (show (d*a)^M.h=1 by rw [mul_pow,ha,hd,one_mul])
  have ht := M.at_occ w g _ (M.all_taken w g hap h₀ j)
  rw [he] at ht
  simpa only [holdsAt,spin_apply,Circle.coe_mul,mul_assoc] using ht

theorem outer_wheel {s : ℕ} (hs : s ∣ M.h) (hn : 0<s)
    (he : ∀ n, M.lit w g (s*n)) : Wheel w (spin g M.u) M.t (M.h/s) := by
  intro d hd
  have hm : 0 < M.h/s := Nat.div_pos (Nat.le_of_dvd M.F.hpos hs) hn
  obtain ⟨n,_,rfl⟩ := of_primitive hm ((M.generator hap).pow_of_dvd hn.ne' hs) hd
  rw [← pow_mul]
  exact M.at_top w g _ (he n).1

end Hepta.Mirror.Hub

