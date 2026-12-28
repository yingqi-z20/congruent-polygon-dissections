module
public import Hepta.TriadMoment
public import Hepta.PetalThree

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


namespace Model.Fits
variable {M : Model} {L : Layout 7} (h : M.Fits L)
include h

theorem after : M.y = M.C + (M.ω:ℂ)*(M.x-M.C) := by
  have hb := h.centered.1
  unfold B at hb
  unfold C
  linear_combination ((-1-2*(M.ω:ℂ))*hb + (2*M.y+(2*(M.ω:ℂ)-1)*M.z)*M.cube)/3

theorem before : M.z = M.C + (M.ω:ℂ)^2*(M.x-M.C) := by
  have he := h.after
  unfold C at he ⊢
  linear_combination -he - (M.x-(M.x+M.y+M.z)/3)*M.cube

def fan : Petal.Fan L 3 where
  pos := by decide
  η := M.ω
  unit := Circle.norm_coe _
  cyc := M.root.pow_eq_one
  c := M.C.re
  g := L.f 2
  rev := false
  perm := Equiv.swap 2 4
  single x := by
    change L.f 0 x = x
    rw [← h]
    simp [g,Placement.atPt,h.fixed]
  paired x := by
    change L.f 1 x = conj x
    rw [← h]
    simp [g,Placement.atPt]
  before x := by
    change L.f 4 x = (M.C.re:ℂ)+(M.ω:ℂ)^2*(L.f 2 x-M.C.re)
    rw [← h,← h,Complex.conj_eq_iff_re.mp h.real]
    simp [g,Placement.atPt,h.before,Circle.coe_mul,Circle.coe_pow]
    ring
  after x := by
    change L.f 3 x = (M.C.re:ℂ)+(M.ω:ℂ)*(L.f 2 x-M.C.re)
    rw [← h,← h,Complex.conj_eq_iff_re.mp h.real]
    simp [g,Placement.atPt,h.after,Circle.coe_mul]
    ring
  middle x := rfl

theorem slope_g (x : ℂ) : h.fan.g x = h.fan.g 0 + (M.a:ℂ)*x := by
  change L.f 2 x = L.f 2 0 + (M.a:ℂ)*x
  rw [← h,← h]
  simp [g,Placement.atPt]

theorem impossible (ha : (M.a:ℂ)^42=1) : False :=
  Petal.no_three ha h.fan rfl M.root h.slope_g

end Model.Fits
end Hepta.Triad

