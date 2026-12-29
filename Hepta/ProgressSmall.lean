module
public import Hepta.ProgressLimit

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

open Q42 Filter
variable (hap : M.a*M.b=1)

include hap

theorem outer_witness (hh : 9<M.h) :
    ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), M.lit w g 0 ∧ (M.t+(M.u:ℂ)*g p)^7=1 := by
  obtain ⟨p,w,i,hp,ha,hb⟩ := M.off_axis hh
  let g := (M.L.f i).symm
  have h : Compass (root 42) := ⟨root_primitive (by decide),isolating⟩
  have hv : M.lit w g 0 := by simp only [lit,top,bot,pow_zero,g,ha,hb,and_self]
  have he : (M.L.f i (g p))^7=1 := by rw [show M.L.f i (g p)=p from
    (M.L.f i).apply_symm_apply _,hp]
  have aux (z : ℂ) (b : Bool) (h : (swapConj b z)^7=1) : z^7=1 := by
    cases b
    · exact h
    rw [swapConj_true,← map_pow] at h
    simpa using congrArg (starRingEnd ℂ) h
  refine ⟨p,w,g,hv,?_⟩
  have H {a : Circle} (h' : a^M.h=1) := M.inner_no_vertex w g hap h hv h'
  generalize g = f at he H ⊢
  fin_cases i
  · change (M.L.f 0 (f p))^7=1 at he
    rwa [M.single] at he
  · change (M.L.f 1 (f p))^7=1 at he
    rw [M.paired,M.single] at he
    exact aux _ true he
  · change (M.L.f 2 (f p))^7=1 at he
    rw [M.left] at he
    exact (H M.roots.1 he).elim
  · change (M.L.f 3 (f p))^7=1 at he
    rw [M.right] at he
    exact (H M.roots.2.1 he).elim
  change (M.L.f 4 (f p))^7=1 at he
  rw [M.third] at he
  exact (H (one_pow _) (by rw [Circle.coe_one,one_mul];exact aux _ _ he)).elim

theorem small_progression : M.h=9 ∨ M.h=12 ∨ M.h=15 ∨ M.h=18 := by
  have := M.nine
  have := M.three
  by_cases hh : 9 < M.h
  · obtain ⟨p,w,g,hv,hp⟩ := M.outer_witness hap hh
    have h : Compass (root 42) := ⟨root_primitive (by decide),isolating⟩
    have := M.corner_limit w g hap h hv hp
    omega
  omega

end Hepta.Mirror.Hub

