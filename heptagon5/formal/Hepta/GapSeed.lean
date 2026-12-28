module
public import Hepta.GapSector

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

open Q42 Gap

def locations (d : Circle) := d^M.h=1 ∧ M.occ w g d=1

theorem seed : ∃ (p : ℂ) (w : Germ M.L p) (s : ℝ), 0<s ∧ s<2 ∧
    M.occ w M.atRoot 1=1 ∧ vacant (M.locations w M.atRoot) s := by
  have h : Compass (root 42) := ⟨root_primitive (by decide),isolating⟩
  obtain ⟨hl,hr⟩ := M.center_in h
  obtain ⟨p,hp,hn,hm⟩ : ∃ p : ℂ, p^7=1 ∧ ¬ M.pair p ∧ M.atRoot p≠0 := by
    rcases M.gate h with ha|ha
    · refine ⟨1,one_pow _,ha.1,?_⟩
      rw [atRoot_apply]
      exact sub_ne_zero.mpr fun he => by rw [← ofReal_one] at he; exact hr.ne' (ofReal_inj.mp he)
    refine ⟨_,h.corner 3,ha.1,?_⟩
    rw [atRoot_apply]
    exact sub_ne_zero.mpr fun he => by rw [he,ofReal_re] at hl;exact lt_irrefl _ hl
  obtain ⟨w⟩ := Germ.exists_germ M.L
    (subset_convexHull ℝ _ (show p∈crown 7 1 from hp.trans (one_pow _).symm))
  have h₀ : ((M.c:ℂ)+M.atRoot p)^7=1 := by rw [atRoot_apply,add_sub_cancel,hp]
  have hu : Wheel.radial p M.c M.atRoot≠0 :=
    div_ne_zero hm (fun he => by simp [he] at h₀)
  obtain ⟨s,hs,ht,hv⟩ := sector (n:=M.h) (M.locations w M.atRoot) (fun _ h => h.1)
    hu (fun d hd => Wheel.radial_fit (M.at_occ w M.atRoot d hd.2) h₀)
  exact ⟨p,w,s,hs,ht,M.seed_occ w hn,hv⟩

end Hepta.Mirror.Hub

