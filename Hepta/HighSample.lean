module
public import Hepta.HighNeighbor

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

def chart : Profile M.F.m := fun i => M.q w g (i.2.val)⁻¹ i.1

theorem iso_view (s x : Circle) (b : Bool) :
    g.trans (viewIso (b,x/s)).symm =
      sample (g.trans (rotation s).toIsometryEquiv) x⁻¹ b := by
  ext z : 1
  apply (viewIso (b,x/s)).injective
  rw [IsometryEquiv.trans_apply,IsometryEquiv.apply_symm_apply,sample_apply]
  have hr : (g.trans (rotation s).toIsometryEquiv) z=(s:ℂ)*g z := rfl
  rw [hr]
  have he : (viewIso (b,x/s)) (swapConj b (((x⁻¹:Circle):ℂ)*((s:ℂ)*g z))) =
      ((x/s:Circle):ℂ)*(((x⁻¹:Circle):ℂ)*((s:ℂ)*g z)) := by
    cases b
    · rfl
    change ((x/s:Circle):ℂ)*conj (conj (((x⁻¹:Circle):ℂ)*((s:ℂ)*g z))) = _
    rw [conj_conj]
  rw [he,Circle.coe_div,Circle.coe_inv]
  have hn := Circle.coe_ne_zero x
  have hm := Circle.coe_ne_zero s
  field_simp

theorem chart_eq (s : Circle) :
    M.D.snapshot s w g = M.chart w (g.trans (rotation s).toIsometryEquiv) := by
  funext ⟨b,x⟩
  change (bit (w.piece (g.trans (viewIso (b,x.val*1/s)).symm)):ℂ)=_
  rw [mul_one,iso_view]
  simp only [chart,q,present,bit]
  split <;> simp_all

def charts := Submodule.span ℂ {f : Profile M.F.m | ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), f = M.chart w g}

theorem chart_mem : M.D.contains M.L M.charts := by
  intro s p w g
  unfold charts
  exact Submodule.subset_span ⟨p,w,_,M.chart_eq w g s⟩

def band (j : ℕ) (b : Bool) :=
  Cycle.fourier (m:=M.F.m) j (fun x => (M.q w g x.val b:ℂ))

theorem pick_chart (j b) : pick j (M.chart w g) b = M.band w g j b := by
  rw [pick_apply,← Equiv.sum_comp (Equiv.inv (Cycle M.F.m))]
  simp [xy,chart,band,Cycle.fourier,mul_comm]

theorem no_band (ha : ∀ p (w : Germ M.L p) g b, M.band w g j b=0) :
    ∀ v ∈ M.charts, pick j v=0 := by
  have he : M.charts ≤ LinearMap.ker (pick j) := by
    unfold charts
    apply Submodule.span_le.mpr
    rintro f ⟨p,w,g,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun b => (M.pick_chart w g j b).trans (ha _ w g b))
  exact fun _ hv => he hv

end Hepta.Mirror.Hub

