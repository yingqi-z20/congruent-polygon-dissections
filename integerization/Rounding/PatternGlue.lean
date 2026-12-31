module

public import Rounding.PatternIso
public import Rounding.PatternTilesBasic

@[expose] public section

/-! Transporting a chosen edge to offset zero makes its status independent
of the base point. In particular every incoming candidate at a given target
can be tested in the one component based at the target. -/

noncomputable section
namespace Rounding.Pattern.Symmetry
variable {Γ : AddSubgroup ℂ} {I S T H : Type}
    [Group H] [MulAction H I] [MulAction H S] [MulAction H T]
    {P : Pattern Γ I S T} {D : Set ℂ} (sym : P.Symmetry H D)

private def chosen (F : ∀ z, z ∈ D → P.E z → ℝ) (z : ℂ) (i : I) (a : Γ) : Prop :=
  ∃ hz, ∃ e : P.E z, e.val = (i,a) ∧ F z hz e = 1

private theorem unique_label {F : ∀ z, z ∈ D → P.E z → ℝ} {z : ℂ} {hz : z ∈ D}
    (hp : (P.graph z).Perfect (fun e => F z hz e = 1))
    (v : P.V z) (r : I → Prop) (a : I → Γ)
    (hr : ∀ e : P.E z, (P.graph z).Incident v e ↔ r e.val.1 ∧ e.val.2 = a e.val.1) :
    ∃! i, r i ∧ chosen F z i (a i) := by
  obtain ⟨e,⟨he,he'⟩,hu⟩ := hp v
  obtain ⟨hr',ha⟩ := (hr e).mp he
  refine ⟨e.val.1, ⟨hr',hz,e,Prod.ext rfl ha,he'⟩, ?_⟩
  rintro i ⟨hi,_,f,hf,hf'⟩
  have hfe : f = e := hu f ⟨(hr f).mpr (by rw [hf]; exact ⟨hi,rfl⟩),hf'⟩
  rw [← hfe,hf]

private theorem match_on_component {F : ∀ z, z ∈ D → P.E z → ℝ}
    (hp : ∀ z hz, (P.graph z).Perfect (fun e => F z hz e = 1))
    {selected : I → ℂ → Prop}
    (slide : ∀ z i a, chosen F z i a ↔ selected i (z + (a : ℂ))) :
    P.Matched D selected := by
  constructor
  · intro i x _ h
    have h' : chosen F x i 0 := (slide x i 0).mpr (by simpa using h)
    obtain ⟨_,e,he,_⟩ := h'
    have hlegal := e.property
    simpa only [he, AddSubgroup.coe_zero, add_zero] using hlegal
  · rintro s x ⟨hs,hx⟩
    let v : P.V x := ⟨(.inl s,0),by simpa [Pattern.layer] using hs⟩
    have h : ∀ e : P.E x, (P.graph x).Incident v e ↔ P.src e.val.1 = s ∧ e.val.2 = 0 := by
      intro e
      rw [Graph.Incident, Subtype.ext_iff, Subtype.ext_iff]
      simp [graph, v]
    have hu := unique_label (hp x hx) v (fun i => P.src i = s) (fun _ => 0) h
    simpa only [slide, AddSubgroup.coe_zero, add_zero] using hu
  · rintro t y ⟨ht,hy⟩
    let v : P.V y := ⟨(.inr t,0),by simpa [Pattern.layer] using ht⟩
    have h : ∀ e : P.E y, (P.graph y).Incident v e ↔
        P.dst e.val.1 = t ∧ e.val.2 = -P.v e.val.1 := by
      intro e
      rw [Graph.Incident, Subtype.ext_iff, Subtype.ext_iff]
      simp [graph, v, eq_neg_iff_add_eq_zero]
    have hu := unique_label (hp y hy) v (fun i => P.dst i = t) (fun i => -P.v i) h
    simpa only [slide, AddSubgroup.coe_neg, sub_eq_add_neg] using hu

/-- A coherent family of perfect matchings gives a symmetry-invariant
choice on the source layers, read directly at offset zero. -/
theorem glue (hD : ∀ z ∈ D, ∀ a : Γ, z + (a : ℂ) ∈ D)
    (F : ∀ z, z ∈ D → P.E z → ℝ)
    (hp : ∀ z hz, (P.graph z).Perfect (fun e => F z hz e = 1))
    (hi : ∀ z hz h (b : Γ) (hz' : sym.g h z + (b : ℂ) ∈ D) e,
      F z hz e = F _ hz' ((sym.iso z (hD z hz) h b).edge e)) :
    ∃ selected : I → ℂ → Prop, P.Matched D selected ∧
      (∀ h i x, x ∈ D → (selected (h • i) (sym.move h (.inl (P.src i)) x) ↔ selected i x)) ∧
      ∀ z hz i, selected i z ↔ ∃ e : P.E z, e.val = (i,0) ∧ F z hz e = 1 := by
  have move {z : ℂ} {i : I} {a : Γ} (hc : chosen F z i a) (h : H) (b : Γ) :
      chosen F (sym.g h z + (b : ℂ)) (h • i) (sym.rot h a + sym.δ h (.inl (P.src i)) - b) := by
    obtain ⟨hz,e,he,hf⟩ := hc
    have hz' := hD _ ((sym.stable h z).mpr hz) b
    refine ⟨hz', (sym.iso z (hD z hz) h b).edge e, ?_, (hi z hz h b hz' e).symm.trans hf⟩
    rw [sym.iso_edge, he]
  let selected (i : I) (x : ℂ) : Prop := chosen F x i 0
  have slide (z : ℂ) (i : I) (a : Γ) : chosen F z i a ↔ selected i (z + (a : ℂ)) := by
    constructor
    · intro hc
      simpa only [selected, sym.g_one, one_smul, sym.rot_one, sym.delta_one, add_zero, sub_self] using move hc 1 a
    · intro hc
      simpa [selected] using move hc 1 (-a)
  have rotate {i : I} {x : ℂ} (hc : selected i x) (h : H) :
      selected (h • i) (sym.move h (.inl (P.src i)) x) := by
    simpa only [selected, sym.move_apply, map_zero, zero_add, sub_self] using
      move hc h (sym.δ h (.inl (P.src i)))
  refine ⟨selected, match_on_component hp slide, ?_, ?_⟩
  · intro h i x _
    refine ⟨?_, fun hc => rotate hc h⟩
    intro hc
    have he := sym.move_mul h⁻¹ h (.inl (P.src i)) x
    rw [inv_mul_cancel, sym.move_one, actTag_inl] at he
    simpa only [sym.src, inv_smul_smul, ← he] using rotate hc h⁻¹
  · intro z hz i
    exact ⟨fun ⟨_,e,he,hf⟩ => ⟨e,he,hf⟩, fun hh => ⟨hz,hh⟩⟩

end Rounding.Pattern.Symmetry
