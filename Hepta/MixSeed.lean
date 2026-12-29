module
public import Hepta.MixTwin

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

open Gap

open Mix Q42 Filter

def quiet (F B : ℝ) := ∀ t : ℝ, -B<t → t<F → t≠0 → M.occ w g (tick t)≠1

theorem lower_seed (hc : M.c<0) :
    ∃ w : Germ M.L Mix.tip, M.occ w M.atRoot 1=1 ∧ M.quiet w M.atRoot (2/7) 0 := by
  obtain ⟨w,hw⟩ := M.tilt
  have hl : ¬M.pair Mix.tip := (M.negative Mix.h hc).2.1
  exact ⟨w,M.seed_occ w hl,fun t ht hu _ => hw t (by simpa using ht) hu⟩

theorem not_one : M.c≠1 := (M.center_in Mix.h).2.ne

theorem upper_seed (hc : 0<M.c) (v : Germ M.L 1) :
    M.occ v M.atRoot 1=1 ∧ M.quiet v M.atRoot (1/7) (1/7) := by
  refine ⟨M.seed_occ v (M.positive Mix.h hc).2.1,?_⟩
  intro t hl hu ht he
  have hh := M.twin_hit v (one_pow _) (tick t) (by rw [one_pow,mul_one];exact near_one hl hu) he
  rw [map_one] at hh
  have hn : (1:ℂ)-M.c≠0 := sub_ne_zero.mpr (by
    rw [← ofReal_one]
    exact fun he => M.not_one (ofReal_inj.mp he.symm))
  have hd : tick t=1 := Circle.ext (by
    rw [Circle.coe_one]
    apply mul_right_cancel₀ hn
    rw [one_mul]
    exact eq_sub_of_add_eq' hh)
  obtain ⟨i,rfl⟩ := tick_iff.mp hd
  have ha : -1 < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
  have hb : i<1 := by exact_mod_cast (show (i:ℝ)<1 by linarith)
  have hi : i=0 := by omega
  exact ht (by rw [hi,Int.cast_zero])

theorem front_seed :
    ∃ (p : ℂ) (w : Germ M.L p), M.occ w M.atRoot 1=1 ∧
      ((M.c<0 ∧ M.quiet w M.atRoot (2/7) 0) ∨ (0<M.c ∧ M.quiet w M.atRoot (1/7) (1/7))) := by
  rcases lt_or_gt_of_ne M.not_origin with hc|hc
  · obtain ⟨w,he,hf⟩ := M.lower_seed hc
    exact ⟨_,w,he,.inl ⟨hc,hf⟩⟩
  obtain ⟨w⟩ := Germ.exists_germ M.L (subset_convexHull ℝ _
    (show (1:ℂ)∈crown 7 1 from rfl))
  obtain ⟨he,hf⟩ := M.upper_seed hc w
  exact ⟨_,w,he,.inr ⟨hc,hf⟩⟩

end Hepta.Mirror.Hub

