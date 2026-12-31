module

public import Poly.AreaAverage
public import Poly.HexPlaneTip
public import Poly.SectorLiftArea
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-! Calibration of the endpoint area on parallelograms, starting from
the volume of the unit square in the complex plane. -/

noncomputable section
namespace Poly.Area
open Hepta Complex MeasureTheory Set HexStrip Diam
open scoped ComplexConjugate

def det (u v : ℂ) := u.re*v.im - v.re*u.im

theorem wedge_eq (u v : ℂ) : wedge u v = 2*I*det u v := by
  apply Complex.ext <;> simp [wedge,det]
  ring

theorem height_eq_det (u v : ℂ) : height u v = det u v / normSq u := by
  change (v/u).im = _
  rw [div_im,det,sub_div,mul_comm u.re]

private def squareMap (u v : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z.re • u + z.im • v
  map_add' z w := by rw [add_re,add_im,add_smul,add_smul]; abel
  map_smul' r z := by simp [smul_add,mul_smul]

private theorem squareMap_det (u v : ℂ) : LinearMap.det (squareMap u v) = det u v := by
  rw [← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coe_basisOneI_repr,coe_basisOneI,squareMap,det]

private def square := measurableEquivRealProd ⁻¹' (Icc (0:ℝ) 1 ×ˢ Icc 0 1)

private theorem square_volume : volume square = 1 := by
  rw [square,volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod,Measure.prod_prod]
  simp

private theorem image_square (u v : ℂ) : squareMap u v '' square = para 0 u v := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.re,hw.1,w.im,hw.2,by simp [squareMap]⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨(a:ℂ)+b*I,?_,?_⟩
    · simp only [square,mem_preimage,measurableEquivRealProd_apply,add_re,ofReal_re,
        mul_re,ofReal_im,I_re,I_im,add_im,mul_im,mul_zero,mul_one,sub_zero,
        add_zero,zero_add]
      exact ⟨ha,hb⟩
    · simp [squareMap]

theorem para_volume (u v : ℂ) : volume.real (para 0 u v) = |det u v| := by
  rw [measureReal_def,← image_square,Measure.addHaar_image_linearMap,square_volume,
    squareMap_det,mul_one,ENNReal.toReal_ofReal (abs_nonneg _)]

theorem cell_region {P : Set ℂ} (hp : Cell P) : Region P := by
  exact ⟨{P},finite_singleton _,fun Q hQ => (mem_singleton_iff.mp hQ).symm ▸ hp,by simp⟩

end Poly.Area
