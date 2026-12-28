module
public import Hepta.SunExp

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)

namespace Sixth


theorem stop [NeZero h] (w : Sixth x b s) (hne : 2*x-b≠0) (ht : 0<D.Q b) : False := by
  let L := Real.log 2/(2*x-b)
  have hl : Real.exp (L*(2*x-b))=2 := by
    rw [show L*(2*x-b)=Real.log 2 from div_mul_cancel₀ _ hne,Real.exp_log (by norm_num)]
  let P := coeff (Real.exp (L*(x-1/6))) (Real.exp (L*(1/3-b)))
  have hb : Near b 2 := by
    simp only [Near,Int.cast_ofNat,abs_lt]
    constructor <;> linarith [w.bl,w.bu]
  refine D.impossible (odd P L) (anti P L) ?_ ht ((w.sign hl hb (by decide)).2 rfl)
  intro t hu
  obtain ⟨u,he,hr⟩ := w.split D hu
  rw [he]
  rcases hr with hr|hr|hr|hr <;> exact (w.sign hl hr (by decide)).1

end Sixth
end Track
end Hepta.Sun

