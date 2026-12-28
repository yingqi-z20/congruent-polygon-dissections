module
public import Hepta.Panel
public import Hepta.Pose42

@[expose] public section
namespace Hepta.Q42

def Step.score (a : Step) (r : Bool) (j : ℕ) : ℕ :=
  if a.rev = r then number a.angle j else 0

def Run.score (w : Run) (r : Bool) (j : ℕ) : ℕ :=
  (Step.mk false 0).score r j + w.pair.score r j + w.a.score r j +
    w.b.score r j + w.c.score r j

def Run.hit (w : Run) (j : ℕ) : Bool :=
  (w.score false j * w.score false (41*j)) % 2689 ==
  (w.score true j * w.score true (41*j)) % 2689

def Run.side (w : Run) : Bool := w.hit 1
def Run.extra (w : Run) : Bool := w.hit 7 && w.hit 14
def Run.triple (w : Run) : Bool := w.hit 1 && w.hit 2

def mainFreq (o : Bool) (k : ℕ) : Bool := k%3 != 0 && (k%2 == 1) == o

def Run.active (w : Run) (k : ℕ) : Bool :=
  mainFreq w.side k || (k%3 != 0 && (w.triple || (w.extra && k%7 == 0)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem table : ∀ w ∈ runs, ∀ k : Fin 42, w.hit k.val = true →
    w.active k.val = true ∧ w.score true k.val % 2689 ≠ 0 := by decide +kernel

noncomputable section
open Jet Finset Polynomial
open scoped ComplexConjugate

set_option maxRecDepth 8192 in
local instance : Fact (Nat.Prime 2689) := ⟨by decide +kernel⟩

def Run.eval (w : Run) {A : Type*} [CommSemiring A] (x : A) (r : Bool) :=
  ∑ i, if (w.atIndex i).rev = r then x ^ (w.atIndex i).angle else 0

def Run.poly (w : Run) (r : Bool) (j : ℕ) : ℤ[X] := w.eval (Polynomial.X ^ j) r

theorem Run.apply_poly (w : Run) {A : Type*} [Field A] (x : A) (r j) :
    aeval x (w.poly r j) = w.eval (x^j) r := by simp [poly,eval,apply_ite (aeval x)]

theorem Run.score_cast (w : Run) (r j) :
    (w.score r j : ZMod 2689) = aeval (10:ZMod 2689) (w.poly r j) := by
  rw [apply_poly]
  have h (i : ℕ) : (number i j : ZMod 2689) = ((10:ZMod 2689)^j)^i := by
    rw [number_cast,← pow_mul,← pow_mul,Nat.mul_comm]
  simp [score,Step.score,eval,Fin.sum_univ_succ,atIndex,h,add_assoc]
  rfl

variable {L : Layout 7} {z : ℂ} {w : Run}

theorem Run.conj_eval (w : Run) (hz : IsPrimitiveRoot z 42) (r j) :
    conj (w.eval (z ^ j) r) = w.eval (z ^ (41*j)) r := by
  have hc : conj z = z ^ 41 := by
    rw [← Complex.inv_eq_conj (hz.norm'_eq_one (by decide))]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',hz.pow_eq_one]
  simp [eval,hc,pow_mul,apply_ite (conj : ℂ →+* ℂ)]

namespace Pose
variable (h : Pose L z w)

def diag (h : Pose L z w) : Diagram h.placements 42 where
  origin := fun _ => 1
  normalized i := by
    rw [Gr.normCoeffs,div_one]
    apply Subtype.ext
    rw [Circle.coe_pow,Circle.coe_one]
    change (z ^ (w.atIndex i).angle) ^ 42 = _
    rw [← pow_mul,Nat.mul_comm,pow_mul,h.prim.pow_eq_one,one_pow]

theorem axis : h.diag.axis = 1 := one_mul _

theorem xy_coeff (i) : xy (h.diag.coeff i) = z^(w.atIndex i).angle := by
  rw [xy,Diagram.coeff_val,diag,div_one]
  rfl

theorem trans (i) : h.diag.trans false i = L.f i 0 := by
  simp [Diagram.trans,Diagram.row,Placement.vec,vect,placements]

theorem base_eq (j) :
    h.diag.base j = ⟨w.eval (z^j) false, w.eval (z^j) true⟩ := by
  have e (i : ℕ) : (z^i)^j = (z^j)^i := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  simp only [Diagram.base,Diagram.panel,Diagram.panelSum,xy_coeff,e,pow_zero,mul_one,Run.eval]
  rfl

theorem test {j} (hd : (h.diag.base j).det = 0) : w.hit j = true := by
  rw [Run.hit,beq_iff_eq]
  apply (ZMod.natCast_eq_natCast_iff _ _ 2689).mp
  rw [Nat.cast_mul,Nat.cast_mul,Run.score_cast,Run.score_cast,Run.score_cast,Run.score_cast,
    ← map_mul,← map_mul]
  apply lift_cyclo h.prim tens (by decide)
  rw [h.base_eq,Panel.det,sub_eq_zero] at hd
  simpa only [map_mul,Run.apply_poly,Run.conj_eval w h.prim] using hd

theorem base_period (j) : h.diag.base (j%42) = h.diag.base j := by
  rw [h.base_eq,h.base_eq,pow_mod_eq h.prim.pow_eq_one]

theorem modes (hw : w ∈ runs) {j} (hd : (h.diag.base j).det = 0) :
    w.active j = true ∧ (h.diag.base j).b ≠ 0 := by
  rw [← h.base_period j] at hd ⊢
  obtain ⟨he,hb⟩ := table w hw ⟨j%42,Nat.mod_lt _ (by decide)⟩ (h.test hd)
  constructor
  · have hp : w.active (j % 42) = w.active j := by
      simp [Run.active,mainFreq,Nat.mod_mod_of_dvd _ (show 3 ∣ 42 by decide),
        Nat.mod_mod_of_dvd _ (show 2 ∣ 42 by decide),Nat.mod_mod_of_dvd _ (show 7 ∣ 42 by decide)]
    exact hp ▸ he
  intro hz
  rw [h.base_eq] at hz
  apply hb
  change w.score true (j%42) % 2689 = _
  rw [← ZMod.val_natCast,Run.score_cast,transfer_cyclo h.prim tens (by decide)
    (show aeval z (w.poly true (j%42)) = 0 by rw [Run.apply_poly]; exact hz)]
  rfl

end Pose
end
end Hepta.Q42

