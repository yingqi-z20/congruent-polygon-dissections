module
public import Hepta.HexWeights

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


variable {v w y : ℕ → Duo}

theorem empty (p q j) : M.D.term j p q 0 = 0 := by
  funext b
  simp [Diagram.term]

theorem erased (hr : M.rev=true) (hs : M.D.Strand v w y) (h : v j false=0) :
    v j=0 := by
  have he := M.aligned hr (hs.zero j)
  funext b;cases b <;> simp [h,he]

theorem strip (ne : M.A≠M.B) (hs : M.D.Strand v w y) (hj : j%6=5) :
    gap (M.D.term (j+3) 0 1 (w (j+3))) +
      (2:ℂ)⁻¹*(-3/4*M.low ((M.u:ℂ)^j)*v j false)
      + (-3/4*M.high ((M.u:ℂ)^(j+2))*v (j+2) false) = 0 := by
  have hr := M.mixed ne
  have hh := congrArg gap (hs.two j)
  simp only [gap_zero,gap_add,gap_scale,M.base_gap] at hh
  have h₄ := M.silent hr (hs.zero (j+4)) (by omega)
  rw [M.s_one (.inl (by omega)),sign,ite_eq_left hr,M.mid ne (by omega) _ _ rfl,
    M.bottom ne hj 2 0 rfl (hs.zero j),M.top ne (by omega) 1 1 rfl (hs.zero (j+2)),
    h₄,M.empty,gap_zero] at hh
  linear_combination hh

theorem budget (ne : M.A≠M.B) (hs : M.D.Strand v w y) (hj : j%6=5)
    (h : v (j+2) false=0) : M.low ((M.u:ℂ)^j)*v j false=0 := by
  have hr := M.mixed ne
  have he := hs.one (j+2)
  rw [M.erased hr hs h,M.silent hr (hs.zero (j+2+2)) (by omega),
      M.empty,M.empty,add_zero,add_zero] at he
  have hu : w (j+3)=0 := M.silent hr he (by omega)
  have hh := M.strip ne hs hj
  rw [h,hu,M.empty,gap_zero] at hh
  linear_combination -8*hh/3

theorem one_bad (ne : M.A≠M.B) :
    ∃ i, ∀ j, M.low (M.phaseAt j)=0 → i=j := by
  by_cases h : ∃ i, M.low (M.phaseAt i)=0
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,fun j hj => M.distinct ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (M.dc ne))
    unfold low at hi hj
    linear_combination hi-hj
  exact ⟨⟨0,M.qpos⟩,fun j hj => (h ⟨j,hj⟩).elim⟩

theorem at_least (ne : M.A≠M.B) : 16 ≤ M.q+1 := by
  obtain ⟨i,hi⟩ := M.one_bad ne
  let idx : Fin M.q ⊕ Unit → ℕ := Sum.elim (fun j => M.start j+2) (fun _ => M.start i)
  have h : 16 ≤ Fintype.card (Fin M.q ⊕ Unit) := by
    apply M.pair_lower (M.mixed ne) idx
    intro v w y hs hz j
    have hu : v (M.start j+2) false=0 := hz (.inl j)
    refine ⟨?_,hu⟩
    rcases mul_eq_zero.mp (M.budget ne hs (M.start_mod j) hu) with he|he
    · rw [← hi j he];exact hz (.inr ())
    exact he
  simpa using h

theorem anchored (ne : M.A≠M.B) : M.a=0 := by
  apply (M.force ne).2.2.resolve_left
  intro h
  have := M.mul
  have := M.at_least ne
  omega

end Hepta.Mirror.Hex

