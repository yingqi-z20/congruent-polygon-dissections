module
public import Hepta.HexTwo

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


/- Explicit integral coefficients and a Bézout certificate.
   experiments/general/hex_certificate.py finds the candidate identities.
   All algebraic checks are proofs by ring normalization. -/
def e1 (c u : ℂ) :=
      (-6*u^5 - 6*u^4 - 6*u^2 - 6*u) +
      (-6*u^5 - 6*u^4 + 6*u^2 + 6*u)*c +
      (6*u^5 - 2*u^4 - 2*u^2 + 6*u)*c^2 +
      (6*u^5 - 2*u^4 + 2*u^2 - 6*u)*c^3

def e2 (c u : ℂ) :=
      (-6*u^8 - 6*u^7 + 30*u^5 + 60*u^4 + 30*u^3 - 6*u - 6) +
      (2*u^8 + 6*u^7 + 18*u^5 - 18*u^3 - 6*u - 2)*c +
      (6*u^8 + 6*u^7 - 6*u^5 - 28*u^4 - 6*u^3 + 6*u + 6)*c^2 +
      (-2*u^8 - 6*u^7 + 6*u^5 - 6*u^3 + 6*u + 2)*c^3

def e3 (c u : ℂ) :=
      (24*u^8 + 60*u^7 + 36*u^6 + 36*u^4 + 60*u^3 + 24*u^2) +
      (-4*u^10 - 16*u^8 - 84*u^7 - 72*u^6 + 72*u^4 + 84*u^3 + 16*u^2 + 4)*c +
      (-8*u^10 + 8*u^8 + 36*u^7 + 36*u^6 + 36*u^4 + 36*u^3 + 8*u^2 - 8)*c^2 +
      (-4*u^10 - 12*u^7 + 12*u^3 + 4)*c^3

set_option maxHeartbeats 3000000 in
theorem expand_test (c d u z : ℂ) :
    test (c*d) d u z = d^4 * (e1 c u*z + e2 c u*z^2 + e3 c u*z^3 +
      (e2 c u*u^2)*z^4 + (e1 c u*u^4)*z^5) := by
  unfold test line other e1 e2 e3
  ring

def g1 (c u : ℂ) :=
      (-3590679969*u^14 - 11597041422*u^13 - 4896986964*u^12 + 23625771636*u^11 + 69692651730*u^10 + 66068300538*u^9 + 28929115089*u^8 - 8177128650*u^7 - 43453915461*u^6 - 68724453780*u^5 - 56714889204*u^4 - 11189644860*u^3 + 6421245144*u^2 + 7955580402*u + 1574843499) +
      (2896628026*u^14 + 17906337480*u^13 + 16165170944*u^12 - 6562538868*u^11 - 41354695902*u^10 - 43664101380*u^9 + 7063688272*u^8 + 14818912758*u^7 - 10594637564*u^6 - 55345564110*u^5 - 40220315082*u^4 - 2706299322*u^3 + 13108162148*u^2 + 11317514898*u + 289538038)*c +
      (-1806314741*u^14 - 4411589490*u^13 - 4155712792*u^12 + 7353575136*u^11 + 10928914716*u^10 - 5472434178*u^9 - 12069747953*u^8 - 6989816784*u^7 + 1429054589*u^6 - 5162270538*u^5 - 15831731094*u^4 - 4879613382*u^3 + 4300670068*u^2 + 4380504444*u + 2328644999)*c^2

def g2 (c u : ℂ) :=
      (3590679969*u^11 + 11597041422*u^10 + 10475801244*u^9 + 1344647058*u^8 - 5485516659*u^7 + 1035674100*u^6 + 715188087*u^5 - 11542969752*u^4 - 13242496716*u^3 - 7955580402*u^2 - 1574843499*u) +
      (961142886*u^11 + 1703620532*u^10 - 5258720004*u^9 - 4712397998*u^8 + 6246510486*u^7 - 3269465168*u^6 - 6974982276*u^5 - 18682262198*u^4 - 6816390948*u^3 + 1379444432*u^2 - 149343120*u)*c +
      (-2629537083*u^11 - 5746609522*u^10 + 3370967316*u^9 + 3369804976*u^8 - 537583575*u^7 - 2692756848*u^6 - 7041044319*u^5 - 7077239350*u^4 - 2248744416*u^3 + 4479622702*u^2 + 1724186619*u)*c^2

def g3 (c u : ℂ) :=
      (1394703570*u^9 - 1235470635*u^8 - 3978922374*u^7 - 6070922853*u^6 + 5556287250*u^5 + 10690966833*u^4 + 1971939591*u^3 - 1379959929*u^2 - 2939394621*u) +
      (2632453798*u^8 - 825440376*u^7 + 1522162312*u^6 - 1868354232*u^5 - 1230795086*u^4 - 194922018*u^3 + 2814333418*u^2 - 308520432*u)*c +
      (-1394703570*u^9 + 1103383521*u^8 + 2906656182*u^7 + 5703513353*u^6 - 3495718650*u^5 - 6700038947*u^4 - 1334308965*u^3 + 580342887*u^2 + 2630874189*u)*c^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem bezout (c u : ℂ) :
    g1 c u*e1 c u + g2 c u*e2 c u + g3 c u*e3 c u =
      29617961472*u^3*(u-1)*(u+1)^4 := by
  unfold g1 g2 g3 e1 e2 e3
  ring

theorem cannot (c u : ℂ) (hu : u≠0) (hn : u^42 ≠ 1)
    (he : e1 c u=0 ∧ e2 c u=0 ∧ e3 c u=0) : False := by
  have h := bezout c u
  rw [he.1, he.2.1, he.2.2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
  have h1 : u-1 ≠ 0 := fun hs => hn (by rw [sub_eq_zero.mp hs,one_pow])
  have h2 : u+1 ≠ 0 := fun hs => hn (by rw [eq_neg_of_add_eq_zero_left hs];norm_num)
  exact (show (29617961472:ℂ)*u^3*(u-1)*(u+1)^4 ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) h1)
      (pow_ne_zero _ h2)) h.symm

end Hepta.Mirror.Hex
