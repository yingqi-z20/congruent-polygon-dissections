module

public import Poly.DirectSixLeading

@[expose] public section

/-! Exact action of the sparse matrix on individual angular modes. -/

noncomputable section
namespace Poly.DirectSix.Series
open Matrix PowerSeries

variable {F : Type} [Field F] {m k : ℕ} {r : F}

def shift (j : Fin m) (b : ℕ) : Fin m :=
  ⟨(j.val + b) % m, Nat.mod_lt _ (Nat.zero_le j.val |>.trans_lt j.isLt)⟩

theorem indexed_mul {R : Type} [CommSemiring R] (b : Fin k → ℕ)
    (v : Fin m → Fin k → R) (w : Fin m → R) (j : Fin m) :
    (indexed m b v *ᵥ w) j = ∑ i, v j i * w (shift j (b i)) := by
  calc
    _ = ∑ l, ∑ i, if shift j (b i) = l then v j i * w l else 0 := by
        simp only [mulVec, dotProduct, indexed, of_apply, Finset.sum_mul, ite_mul, zero_mul,
          Fin.ext_iff, shift]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem wave_shift (hr : r^m = 1) (s : ℕ) (j : Fin m) (b : ℕ) :
    wave r s (shift j b) = wave r s j * (r^s)^b := by
  have hx : (r^s)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hr,one_pow]
  exact (reduce_power hx (j.val+b)).symm.trans (pow_add _ _ _)

theorem wave_add (r : F) (j : Fin m) (s t : ℕ) :
    wave r (s+t) j = wave r s j * wave r t j := by
  rw [wave,pow_add,mul_pow,wave,wave]

theorem wave_mod (hr : r^m = 1) (s : ℕ) (j : Fin m) :
    wave r s j = wave r (s%m) j := by
  exact congrArg (· ^ j.val) (reduce_power hr s)

def moment (r : F) (b : Fin k → ℕ) (w : Fin k → F) (s d : ℕ) : F :=
  ∑ i, (r^s)^(b i) * (w i ^ d / (d.factorial:F))

def phase (r : F) (b : Fin k → ℕ) (s : ℕ) : F := ∑ i, (r^s)^(b i)

@[simp] theorem moment_zero (r : F) (b : Fin k → ℕ) (w : Fin k → F) (s : ℕ) :
    moment r b w s 0 = phase r b s := by simp [phase,moment]

theorem phase_mod (hr : r^m = 1) (s : ℕ) (b : Fin k → ℕ) :
    phase r b s = phase r b (s%m) := by
  unfold phase
  rw [reduce_power hr s]

def input (U : ℕ → Fin m → F) (j : Fin m) : PowerSeries F :=
  PowerSeries.mk fun n => U n j

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "S" => PowerSeries K

def response (b : Fin k → ℕ) (z : Fin m → Fin k → F)
    (U : ℕ → Fin m → F) (j : Fin m) (n l : ℕ) : F :=
  ∑ i, U l (shift j (b i)) * (z j i ^ (n-l) / ((n-l).factorial:F))

theorem output {v : Fin m → Fin k → S} {z : Fin m → Fin k → K}
    (hv : ∀ j i, ExpTo (z j i) (v j i)) (b : Fin k → ℕ) (U : ℕ → Fin m → K)
    (j : Fin m) {n : ℕ} (hn : n < p) :
    PowerSeries.coeff n ((indexed m b v *ᵥ input U) j) =
      ∑ l ∈ Finset.range (n+1), response b z U j n l := by
  rw [indexed_mul,map_sum]
  unfold response
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun l d => PowerSeries.coeff l (input U (shift j (b i))) * PowerSeries.coeff d (v j i))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hv j i _ (by omega),input,PowerSeries.coeff_mk]

theorem phase_reaches {r : K} (hr : r^m = 1) {v : Fin m → Fin k → S}
    {z : Fin m → Fin k → K} (hv : ∀ j i, ExpTo (z j i) (v j i))
    (b : Fin k → ℕ) (s : Fin m) :
    Reaches (indexed m b v) r s (phase r b s) := by
  refine ⟨0,input (fun _ => wave r s),fun j n hn => ?_⟩
  have h0 : n = 0 := by omega
  subst n
  rw [output hv _ _ _ (Fact.out : p.Prime).pos]
  simp [response,wave_shift hr,phase,Finset.mul_sum]

end Poly.DirectSix.Series
