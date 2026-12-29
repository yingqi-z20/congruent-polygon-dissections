module
public import Hepta.SunSharp
public import Hepta.SunGap

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


variable (M)

def Sole (p : ℂ) := ∀ w : Germ M.L p, M.q w (M.L.f 0).symm 1 false=1

theorem sole_at (hh : ¬M.cluster p) (hn : conj p∉M.L.part 0) : M.Sole p := by
  intro v
  obtain ⟨i,hi⟩ := (v.coverage _).mp v.root
  have he : p∈M.L.part i := by
    exact (M.L.region i).closed.mem_of_tendsto v.near ((v.label _ i).mp hi)
  fin_cases i
  · exact (M.q_pos v _).mpr hi
  · obtain ⟨z,hz,hf⟩ := he
    change M.L.f 1 z=p at hf
    rw [M.paired] at hf
    exact (hn ⟨z,hz,by rw [← hf,conj_conj]⟩).elim
  · exact (hh (.inl he)).elim
  · exact (hh (.inr (.inl he))).elim
  exact (hh (.inr (.inr he))).elim

theorem separated (hc : 0<M.c) (hn : ¬M.E 64 0) (hu : ‖p‖=1) (hb : p.re<1) :
    ¬M.cluster p := by
  intro h
  obtain ⟨z,hz,hv⟩ := M.three_points h
  have he := M.sharp_radius hn hz
  rw [hv] at he
  have ht := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [Complex.sq_norm,normSq_sub,← Complex.sq_norm,← Complex.sq_norm,hu,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,conj_ofReal,mul_re,ofReal_im,mul_zero,sub_zero,ofReal_re] at ht
  linarith only [ht,mul_lt_mul_of_pos_right hb hc]

theorem high_tip (hc : 0<M.c) (hn : ¬M.E 64 0) (hp : p^7=1) (hb : p.re<1) :
    M.pair p ∧ ¬M.cluster p ∧ ¬M.cluster (conj p) := by
  have hh := M.separated hc hn (unit7 hp) hb
  have hf : p∈Hepta.frame 7 1 := subset_convexHull ℝ _ (hp.trans (one_pow _).symm)
  exact ⟨Classical.byContradiction fun he => hh (M.packed hf he),hh,
    M.separated hc hn (by rw [norm_conj];exact unit7 hp) (by rwa [conj_re])⟩

theorem v_below {k : ℕ} (hl : 0<k) (hu : k≤3) : (V k).re<1 := by
  rw [V,ray_real,← Real.cos_zero]
  have h₁ : 0<(k:ℝ) := by exact_mod_cast hl
  have h₂ : (k:ℝ)≤3 := by exact_mod_cast hu
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (mul_le_of_le_one_left Real.pi_pos.le (by linarith)) (by positivity)

theorem all_tips (hc : 0<M.c) (hn : ¬M.E 64 0) {k : ℕ} (hl : 0<k) (hu : k≤3) :
    M.pair (V k) ∧ ¬M.cluster (V k) ∧ ¬M.cluster (conj (V k)) :=
  M.high_tip hc hn (vertex_seven k) (v_below hl hu)

end Hepta.Mirror.Hub

