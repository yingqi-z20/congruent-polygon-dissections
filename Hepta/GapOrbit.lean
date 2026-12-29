module
public import Hepta.GapBanned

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

open Gap

def bearing (u : Site) := M.a^u.i*M.b^u.j

theorem bearing_mem (u : Site) : (M.bearing u)^M.h=1 := by
  rw [bearing,mul_pow,zpower_swap,zpower_swap,M.roots.1,M.roots.2.1,one_zpow,one_zpow,one_mul]

theorem bearing_l (u : Site) (b : Bool) : M.bearing (u.go b 0)=
    M.bearing u*M.a^(if b then (-1:ℤ) else 1) := by
  simp only [bearing,Site.go,ite_true,zpow_add]
  ac_rfl

theorem bearing_r (u : Site) (b : Bool) : M.bearing (u.go b 1)=
    M.bearing u*M.b^(if b then (-1:ℤ) else 1) := by
  simp [bearing,Site.go,zpow_add,mul_assoc]

def orbit (hr : M.rev=false) (ho : M.occ w g 1=1) : Lamps where
  occ u := M.occ w g (M.bearing u)
  q u := M.q w g (M.bearing u.pt) u.b
  root := by simpa [bearing,Gap.origin] using ho
  cap _ := M.occ_bound _ _ _
  law u b := by
    change M.occ w g (M.bearing u) = M.q w g (M.bearing (u.go (!b) 0)) b +
      M.q w g (M.bearing (u.go (!b) 1)) b + M.q w g (M.bearing u) b
    rw [bearing_l,bearing_r]
    cases b
    · simp [occ,hr,div_eq_mul_inv]
    rw [M.balance]
    simp [hr]

def handed (d : Bool) (a : Circle) := if d then a⁻¹ else a

theorem pos_angle {v : Params} {d : Bool} (ha : tick v.x=handed d M.a)
    (hb : tick v.y=handed d M.b) (u : Site) :
    tick (coord v u)=handed d (M.bearing u) := by
  rw [coord,tick_add,tick_mul,tick_mul,ha,hb]
  cases d
  · rfl
  simp [handed,bearing,mul_comm]

theorem normal (hr : M.rev=false) (hn : ¬M.AP) {v : Params} {d : Bool}
    (ha : tick v.x=handed d M.a) (hb : tick v.y=handed d M.b)
    (u : Site) (hu : banned u) (k : ℤ) : coord v u≠k := by
  intro he
  have hh := M.pos_angle ha hb u
  rw [he,tick_iff.mpr ⟨k,rfl⟩] at hh
  apply M.forbidden hr hn u hu
  change M.bearing u=1
  cases d <;> simpa [handed] using hh.symm

end Hepta.Mirror.Hub

