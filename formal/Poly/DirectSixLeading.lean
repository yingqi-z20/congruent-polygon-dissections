module

public import Poly.DirectSixSeries
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Lower bounds from leading Fourier coefficients

For each output mode we may choose a different series of input vectors.
If its first nonzero coefficient lies in that mode, it contributes one
to a rank lower bound. No assumption of constant rank is necessary.
-/

noncomputable section
namespace Poly.DirectSix.Series
open PowerSeries Matrix

variable {F : Type} [Field F] {m k : ℕ}
local notation "PS" => PowerSeries F

def wave (r : F) (s : ℕ) (j : Fin m) := (r^s)^j.val

def Reaches (A : Matrix (Fin m) (Fin m) PS) (r : F) (s : Fin m) (a : F) : Prop :=
  ∃ (d : ℕ) (w : Fin m → PS), ∀ (j : Fin m) (n : ℕ), n ≤ d →
    PowerSeries.coeff n ((A *ᵥ w) j) = if n = d then wave r s j * a else 0

theorem reaches_zero (A : Matrix (Fin m) (Fin m) PS) (r : F) (s : Fin m) :
    Reaches A r s 0 := by
  exact ⟨0,0,fun j n _ => by simp⟩

theorem divide_leading {A : Matrix (Fin m) (Fin m) PS} {r : F} {s : Fin m} {a : F}
    (h : Reaches A r s a) :
    ∃ (d : ℕ) (w v : Fin m → PS), ∀ j, (A *ᵥ w) j = v j * PowerSeries.X^d ∧
      constantCoeff (v j) = wave r s j * a := by
  obtain ⟨d,w,hw⟩ := h
  have hdiv (j) : (PowerSeries.X:PS)^d ∣ (A *ᵥ w) j :=
    X_pow_dvd_iff.mpr fun n hn => (hw j n hn.le).trans (ite_eq_right hn.ne)
  choose v hv using hdiv
  refine ⟨d,w,v,fun j => ⟨(hv j).trans (mul_comm ..), ?_⟩⟩
  have he := hw j d le_rfl
  rw [ite_eq_left rfl,hv] at he
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_X_pow_mul (v j) d 0,zero_add]
  exact he

theorem leading_rank [DecidableEq F] {r : F} (hr : IsPrimitiveRoot r m)
    {A : Matrix (Fin m) (Fin m) PS} (a : Fin m → F) (ha : ∀ s, Reaches A r s (a s)) :
    Fintype.card {s : Fin m // a s ≠ 0} ≤ (A.map (embed F)).rank := by
  choose d w v hv using fun s => divide_leading (ha s)
  let W := Matrix.of fun j s => w s j
  let V := Matrix.of fun j s => v s j
  let D := diagonal (fun s => (PowerSeries.X : PS) ^ d s)
  let U := (vandermonde (fun s : Fin m => r^s.val))ᵀ
  have he : A * W = V * D := by
    ext j s : 1
    unfold D
    rw [mul_diagonal]
    exact (hv s j).1
  have hV : V.map constantCoeff = U * diagonal a := by
    ext j s : 1
    rw [mul_diagonal]
    exact (hv s j).2
  have hu : U.det ≠ 0 := by
    rw [show U = (vandermonde fun s : Fin m => r^s.val)ᵀ from rfl,det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr fun i j e => Fin.ext (hr.pow_inj i.isLt j.isLt e)
  have hd : (D.map (embed F)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    have he' := IsFractionRing.injective PS (FractionRing PS) (h.trans (map_zero (embed F)).symm)
    unfold D at he'
    rw [det_diagonal] at he'
    exact (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ X_ne_zero) he'
  have hi := Rank.specialize_rank V (embed F)
    (IsFractionRing.injective PS (FractionRing PS)) (constantCoeff (R:=F))
  rw [hV,rank_mul_eq_right_of_det_ne_zero _ _ hu,rank_diagonal] at hi
  apply hi.trans
  rw [← rank_mul_eq_left_of_det_ne_zero _ _ hd,← Matrix.map_mul,← he,Matrix.map_mul]
  exact rank_mul_le_left _ _

end Poly.DirectSix.Series
