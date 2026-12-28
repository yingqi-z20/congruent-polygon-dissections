module
public import Hepta.MixWall
public import Hepta.MixNegShort

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Normal
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}

open Play
variable (a : M.Normal x y)
include a


theorem long_half (d : Long M x y) : M.E 64 20 ∧ x+y=1/2 ∧ 5/56≤x ∧ x≤3/28 ∧ ¬M.E 72 0 := by
  suffices he : M.E 64 20 from ⟨he,a.exceptional d he⟩
  by_contra hn
  obtain ⟨w,hw,hr⟩ := M.long_radius (M.low20 d.1 hn) (a.half d)
  by_cases he : M.E 84 0
  · by_cases hh : M.E 98 0
    · have hf := M.low7 d.1 (fun h => a.blocked negNarrow_closed (by simp [negNarrow]) (a.base d) hh h)
      obtain ⟨s,hs,hq⟩ := M.middle_ray (a.half d) hw
      exact wall (b:=3/14) hq hf (by norm_num) hr hs.le (by norm_num) (by norm_num) (by norm_num)
        (by linarith [reach112.1]) (by linarith [reach112.1])
    have hf := M.low14 d.1 (fun h => a.blocked negMedium_closed (by simp [negMedium]) (a.base d) he h)
    obtain ⟨s,hs,hq⟩ := M.middle_ray hh hw
    exact wall (b:=17/112) hq hf (by norm_num) hr hs.le (by norm_num) (by norm_num) (by norm_num)
      (by linarith [reach98.1]) (by linarith [reach98.1])
  obtain ⟨s,hs,hq⟩ := M.middle_ray he hw
  exact wall (b:=11/112) hq (M.low20 d.1 hn) le_rfl hr hs.le le_rfl (by norm_num) (by norm_num)
    (by linarith [reach84.1]) (by linarith [reach84.1])

theorem remaining_negative (hc : M.c<0) :
    (5/7<y-x ∧ 2/21≤x+(1-y) ∧ x+(1-y)≤1/4 ∧ 13/100< -M.c ∧ ¬M.cluster (V 1)) ∨
    (x+y=1/2 ∧ 5/56≤x ∧ x≤3/28 ∧ ¬M.E 72 0 ∧ ¬M.cluster (V 1) ∧ ¬M.cluster (V 2)) := by
  rcases lt_or_gt_of_ne a.no_edge with hd|hd
  · obtain ⟨_,he,hl,hu,hn⟩ := a.long_half ⟨hc,hd⟩
    refine .inr ⟨he,hl,hu,hn,?_,M.no_second_small hc hn⟩
    rw [v1]
    apply M.cutoff hc hn (by decide) (by norm_num) (by norm_num)
    exact (mul_nonpos_of_nonpos_of_nonneg hc.le (sin_turn (by norm_num) (by norm_num)).le).trans
      (sin_turn (by norm_num) (by norm_num)).le
  exact .inl ⟨hd,M.not_short a.steps,a.short_size hd hc,a.away13 hd hc,a.outer_vertex hd hc⟩

end Hepta.Mirror.Hub.Normal

