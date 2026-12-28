module
public import Hepta.PetalFrame

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

namespace Fan
variable {n : ℕ} {L : Layout 7} (F : Fan L n)

def other : Fan L n where
  pos := F.pos
  η := conj F.η
  unit := by rw [norm_conj,F.unit]
  cyc := by rw [← map_pow,F.cyc,map_one]
  g := F.g
  rev := F.rev
  c := F.c
  perm := (Equiv.swap 2 3).trans F.perm
  single x := F.single x
  paired x := F.paired x
  before x := by
    change L.f (F.perm 3) x = _
    rw [F.after,← map_pow,← F.reverse,conj_conj]
  after x := by
    change L.f (F.perm 2) x = _
    rw [F.before,F.reverse]
  middle x := F.middle x

include F in
theorem bounded (i : Fin 5) : ‖L.f i 0‖ ≤ 2 := by
  obtain ⟨x,hx⟩ := L.thick
  have he (j : Fin 5) : ‖L.f j x‖ ≤ 1 := frame_disk (L.sub j ⟨x,interior_subset hx,rfl⟩)
  have hh := he (F.perm 0)
  rw [F.single] at hh
  have ht := dist_triangle (L.f i 0) (L.f i x) 0
  rw [IsometryEquiv.dist_eq,dist_zero_left,dist_zero_right,dist_zero_right] at ht
  linarith [he i]

theorem offset (h : 1 ≤ ‖F.η-conj F.η‖) : ‖F.g 0-F.c‖ ≤ 4 ∧ |F.c| ≤ 6 := by
  have ha := F.bounded (F.perm 2)
  have hb := F.bounded (F.perm 3)
  rw [F.before,← F.reverse] at ha
  rw [F.after] at hb
  have hp : ‖F.g 0 - F.c‖ ≤ 4 := by
    have ht := (norm_sub_le _ _).trans (add_le_add hb ha)
    rw [add_sub_add_left_eq_sub,← sub_mul,norm_mul] at ht
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) h) (by linarith)
  refine ⟨hp,?_⟩
  have hh := norm_sub_le ((F.c:ℂ)+F.η*(F.g 0-F.c)) (F.η*(F.g 0-F.c))
  rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,norm_mul,F.unit,one_mul] at hh
  linarith

theorem geometric {s : Setup} {L : Layout 7} {ρ : ℂ} (h : Compass ρ) (F : Fan L s.n)
    (hd : 1 ≤ ‖ρ^s.arc-conj (ρ^s.arc)‖) (he : F.η = ρ^s.arc)
    (hg : ∀ x, F.g x = F.g 0 + ρ^s.h*x) (hb : Block s) : False := by
  rw [← he] at hd
  obtain ⟨hp,hc⟩ := F.offset hd
  obtain ⟨t,ht,hc,hp⟩ := Axis.param h hc hp
  apply hb (F:=F) (ρ:=ρ) (t:=t)
  refine ⟨h,ht,hc,he,fun x => ?_⟩
  rw [hg,Param.leg,ite_eq_left rfl,hp,← hc,add_sub_cancel]

theorem orient {s : Setup} {L : Layout 7} {ρ : ℂ} (h : Compass ρ) (F : Fan L s.n)
    (hd : 1 ≤ ‖ρ^s.arc-conj (ρ^s.arc)‖) (he : F.η = ρ^s.arc ∨ conj F.η = ρ^s.arc)
    (hg : ∀ x, F.g x = F.g 0 + ρ^s.h*x) (hb : Block s) : False := by
  rcases he with he|he
  · exact F.geometric h hd he hg hb
  · exact F.other.geometric h hd he hg hb

end Fan
end Hepta.Petal
