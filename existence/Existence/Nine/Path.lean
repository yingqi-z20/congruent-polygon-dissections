module

public import Existence.Nine.PathLink

/-! The bounded-path and period hypotheses of the exact balancing
criterion. An outer vertex first moves into the central disk. The
displacements of this descent lie in a finite, base-independent set, so
folding can compensate for them by uniformly bounded words. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open Rounding

namespace Paths

theorem cover (hl : 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1/20) (hb : Disk) :
    pat.PeriodCover D := by
  refine ⟨gen,turn gen 3,basis_li hl.1,?_⟩
  intro z _
  obtain ⟨m,n,h⟩ := reduce (a := gen) hl.1 z
  exact ⟨m,n,.inl 0,hb (h.trans (by change 2*‖lam‖ ≤ _; linarith [hl.2]))⟩

variable {z : ℂ}

private theorem at_center (hb : Disk) (hs : Small)
    (s : ZMod 3) (a : Γ) (ha : z + (a:ℂ) ∈ P) (h : ‖z + (a:ℂ)‖ ≤ 3/20) (m : ℕ) :
    ∃ x : Center z, (pat.graph z).Link (src z s a ha) (node hb z x) (4*m+40) := by
  obtain ⟨n,hr,hn⟩ := hs s 0 h h (.inl rfl)
  exact ⟨⟨a,h⟩,(fixed_end (ha := ha) (hb := hb h) hr).mono (by omega)⟩

theorem to_center (hz : z ∈ D) (hb : Disk) (hs : Small) (hd : Descent)
    (s : ZMod 3) (a : Γ) (ha : z + (a:ℂ) ∈ P) (m : ℕ)
    (hm : 1000*‖z + (a:ℂ)‖^2 ≤ (m:ℝ)) :
    ∃ x : Center z, (pat.graph z).Link (src z s a ha) (node hb z x) (4*m+40) := by
  induction m generalizing s a with
  | zero =>
    apply at_center hb hs
    rw [Nat.cast_zero] at hm
    nlinarith
  | succ m ih =>
    by_cases hr : ‖z + (a:ℂ)‖ ≤ 3/20
    · exact at_center hb hs s a ha hr _
    obtain ⟨t,y,n,hroute,hn,hy⟩ := hd s (add_D hz (Γ_mem a.property)) ha (lt_of_not_ge hr)
    obtain ⟨b,hb',he,hl⟩ := realize hroute a ha rfl
    obtain ⟨x,hx⟩ := ih t b hb' (by rw [he]; rw [Nat.cast_succ] at hm; linarith)
    exact ⟨x,(hl.trans hx).mono (by omega)⟩

theorem all_center (hz : z ∈ D) (hb : Disk) (hs : Small) (hd : Descent) (hi : Incoming)
    (v : pat.V z) : ∃ x : Center z, (pat.graph z).Link v (node hb z x) 4041 := by
  have h₀ (s : ZMod 3) (a : Γ) (ha : z + (a:ℂ) ∈ P) :
      ∃ x : Center z, (pat.graph z).Link (src z s a ha) (node hb z x) 4040 :=
    to_center hz hb hs hd s a ha 1000 (by
      norm_num
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_P ha) 2])
  rcases v with ⟨⟨s|⟨⟩,a⟩,ha⟩
  · obtain ⟨x,h⟩ := h₀ s a ha
    exact ⟨x,h.mono (by decide)⟩
  · obtain ⟨i,h⟩ := hi _ (add_D hz (Γ_mem a.property)) ha
    obtain ⟨b,hb',_,hl⟩ := back a ha i h
    obtain ⟨x,hx⟩ := h₀ (pat.src i) b hb'
    exact ⟨x,hl.trans hx⟩

end Paths

open Paths

private theorem via_center (hl : 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1/20) (hb : Disk) (hs : Small)
    (m : ℕ) (hm : ∀ z ∈ D, ∀ v : pat.V z,
      ∃ x : Center z, (pat.graph z).Link v (node hb z x) m) : pat.BoundedPaths D := by
  obtain ⟨K,hK⟩ := fold (a := gen) hl.1 hl.2 40
  have ex (b : Γ) := Generate.exists_steps (Set.range (turn gen)) (40+K) b
    (by rw [generates]; exact AddSubgroup.mem_top _)
  choose C hC using ex
  let B := (pat.steps m).sup C
  apply boundedPaths_of_generators generates (m+K+B) (40+K)
  intro z hz
  obtain ⟨f,hf,ht⟩ := hK (pat.graph z) z (node hb z) (jumps hb hs z)
  refine ⟨f,?_,ht⟩
  intro v
  obtain ⟨x,hx⟩ := hm z hz v
  have hdelta : x.val - v.val.2 ∈ pat.steps m := Pattern.link_steps (P := pat) (z := z) (x := v) (y := node hb z x) hx
  have he := hC (x.val - v.val.2) (pat.graph z) f ht v.val.2
  rw [add_comm v.val.2, sub_add_cancel] at he
  exact (hx.trans (hf x)).trans (he.symm.mono (Finset.le_sup hdelta))

/-- Combine the outer descent and central walks. The incoming edge for
an arbitrary target will follow from the incoming weight identity. -/
theorem path_criterion (hl : 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1/20) (hb : Disk) (hs : Small)
    (hd : Descent) (hi : Incoming) : pat.PeriodCover D ∧ pat.BoundedPaths D := by
  refine ⟨cover hl hb,?_⟩
  exact via_center hl hb hs 4041 (fun _ hz => all_center hz hb hs hd hi)

end Existence.Nine
