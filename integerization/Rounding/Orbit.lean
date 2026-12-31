module

public import Rounding.OrbitComponent
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Plane criteria for separation of the components of the orbit graph
in lemma D of `families/整格坐标.md`. Physical coordinates need not
distinguish different layers. No discreteness of Λ is assumed. -/

noncomputable section
namespace Rounding.Orbit
variable {V E H : Type} {G : Graph V E}

theorem Connected.displacement {x y : V} (h : Connected G x y) (Λ : AddSubgroup ℂ)
    (pos : V → ℂ) (hstep : ∀ e, pos (G.dst e) - pos (G.src e) ∈ Λ) :
    pos y - pos x ∈ Λ := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨p,hp,hl⟩ := hn.trip
  clear hn hl
  induction hp with
  | nil => rw [sub_self]; exact Λ.zero_mem
  | forward e _ ih =>
    simpa only [sub_add_sub_cancel] using Λ.add_mem ih (hstep e)
  | reverse e _ ih =>
    simpa only [neg_sub,sub_add_sub_cancel] using Λ.add_mem ih (Λ.neg_mem (hstep e))

variable [Group H] [MulAction H V]

theorem plane_separated (Λ : AddSubgroup ℂ) (pos : V → ℂ) (h : H → ℂ → ℂ)
    (hstep : ∀ e, pos (G.dst e) - pos (G.src e) ∈ Λ)
    (hact : ∀ γ v, pos (γ • v) - h γ (pos v) ∈ Λ)
    (hne : ∀ (γ : H), γ ≠ 1 → ∀ v, pos v - h γ (pos v) ∉ Λ) : Separated G H := by
  intro γ v hv
  by_contra hγ
  apply hne γ hγ v
  simpa only [sub_sub_sub_cancel_left] using
    Λ.sub_mem (hact γ v) (hv.displacement Λ pos hstep)

/-- For just one component, it suffices to exclude fixed points modulo Λ
at its base vertex. The translation term may depend on the group element. -/
theorem affine_component (Λ : AddSubgroup ℂ) (pos : V → ℂ) (h : H → ℂ →+ ℂ)
    (c : H → ℂ) (hstep : ∀ e, pos (G.dst e) - pos (G.src e) ∈ Λ)
    (hact : ∀ γ v, pos (γ • v) = h γ (pos v) + c γ)
    (hΛ : ∀ γ, Λ.map (h γ) = Λ) (hc : ∀ γ, c γ ∈ Λ) (x : V)
    (hne : ∀ (γ : H), γ ≠ 1 → pos x - h γ (pos x) ∉ Λ) :
    SeparatedAt G H x := by
  intro γ hγ
  rw [Set.disjoint_left]
  rintro _ ⟨v,hv,rfl⟩ hw
  apply hne γ hγ
  have h₁ : h γ (pos v - pos x) ∈ Λ := by
    rw [← hΛ γ]
    exact AddSubgroup.mem_map.mpr ⟨_,Connected.displacement hv Λ pos hstep,rfl⟩
  have h₂ := Connected.displacement hw Λ pos hstep
  rw [map_sub] at h₁
  rw [hact] at h₂
  have h₃ : h γ (pos v) + c γ - h γ (pos x) ∈ Λ := by
    rw [add_sub_right_comm]
    exact Λ.add_mem h₁ (hc γ)
  simpa only [sub_sub_sub_cancel_left] using Λ.sub_mem h₃ h₂

/-- The rotation criterion in the manuscript's scalar notation. -/
theorem rotation_component (Λ : AddSubgroup ℂ) (pos : V → ℂ) (ρ : H → ℂ)
    (hstep : ∀ e, pos (G.dst e) - pos (G.src e) ∈ Λ)
    (hact : ∀ γ v, pos (γ • v) = ρ γ * pos v)
    (hΛ : ∀ γ, Λ.map (AddMonoidHom.mulLeft (ρ γ)) = Λ) (x : V)
    (hne : ∀ (γ : H), γ ≠ 1 → (1 - ρ γ) * pos x ∉ Λ) :
    SeparatedAt G H x := by
  refine affine_component Λ pos (fun γ => AddMonoidHom.mulLeft (ρ γ))
    (fun _ => 0) hstep (fun γ v => ?_) hΛ (fun _ => Λ.zero_mem) x (fun γ hγ => ?_)
  · rw [add_zero]
    exact hact γ v
  · change pos x - ρ γ * pos x ∉ Λ
    simpa only [sub_mul,one_mul] using hne γ hγ

end Rounding.Orbit
