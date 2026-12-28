module
public import Hepta.HighOrbit
public import Hepta.RailCode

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

def bend := M.a*M.b

def lane (x : Circle) (i : ℕ) : Rail.Tile :=
  let z := x*M.bend^i
  ⟨M.q w g (z/M.a) false,M.q w g z false,M.q w g (z/M.b) false,
    M.q w g (z*M.b) true,M.q w g z true,M.q w g (z*M.a) true⟩

theorem choices (hr : M.rev=false) (x : Circle) (i : ℕ) :
    ∃ k : Fin 10, M.lane w g x i=tile k.val := by
  apply Rail.row
  · have e := M.balance w g (x*M.bend^i)
    rw [occ,hr,Bool.not_false] at e
    dsimp [lane]
    omega
  have h := M.occ_bound w g (x*M.bend^i)
  rw [occ,hr] at h
  dsimp [lane]
  omega

def cord (x : Circle) (j : ℕ) : ℕ :=
  let y := x*M.bend^j
  digit (M.q w g (y/M.a) false) (M.q w g (y/M.a) true)
    (M.q w g y false) (M.q w g y true)

theorem before (hd : orderOf M.bend=d) (hp : 0<d) (x : Circle) :
    Rail.prev d (M.lane w g x)=M.cord w g x := by
  funext j
  have eh : M.bend^((j+d-1)%d)*M.bend=M.bend^j := by
    rw [← hd,pow_mod_orderOf,pow_sub_one_mul (by omega),pow_add,pow_orderOf_eq_one,mul_one]
  have h : x*M.bend^((j+d-1)%d)*M.b=x*M.bend^j/M.a := by
    apply (eq_div_iff_mul_eq').mpr
    rw [mul_assoc,mul_comm M.b,← bend,mul_assoc,eh]
  dsimp [Rail.prev,lane,cord]
  rw [h]

theorem after (hd : orderOf M.bend=d) (x : Circle) :
    post d (M.lane w g x)=M.cord w g (x*M.a) := by
  funext j
  have eh : M.bend^((j+1)%d)=M.bend^j*M.bend := by rw [← hd,pow_mod_orderOf,pow_succ]
  have h : x*M.bend^((j+1)%d)/M.b=x*M.a*M.bend^j := by
    rw [eh,bend,div_eq_iff_eq_mul]
    ac_rfl
  dsimp [post,lane,cord]
  rw [h, mul_right_comm x M.a, mul_div_cancel_right]

theorem across (hd : orderOf M.bend=d) (x : Circle) :
    (fun j => M.cord w g x ((j+1)%d))=M.cord w g (x*M.bend) := by
  funext j
  dsimp [cord]
  rw [← hd,pow_mod_orderOf,pow_succ, mul_right_comm x M.bend,←mul_assoc]

end Hepta.Mirror.Hub

