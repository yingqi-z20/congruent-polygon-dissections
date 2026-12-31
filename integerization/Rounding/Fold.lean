module

public import Rounding.Lattice
public import Rounding.Period

@[expose] public section

/-! Periodization along the physical image of the kernel agrees with
regrouping edges by projected source coordinate and label. -/

noncomputable section
namespace Rounding.Fold
open scoped Classical

variable {Γ : AddSubgroup ℂ} {d Q : ℕ} {P : Γ →+ Grid d}
    {R : ℝ} {D : Finset Γ} {K : Γ → ℕ} {V E I : Type} {G : Graph V E}

abbrev period (P : Γ →+ Grid d) : AddSubgroup ℂ := P.ker.map Γ.subtype

/-- A lift of the chosen grid coordinate identifies the nonzero summands
on the two sides, so no separate summability hypothesis is required. -/
theorem flux_rep (S : Lattice.Component G P Q R D K)
    (kind : E → I) (z : E → ℝ) (base : ℂ) (W : I → ℂ → ℝ)
    (hinj : ∀ e f, kind e = kind f → S.x (G.src e) = S.x (G.src f) → e = f)
    (hz : ∀ e, z e = W (kind e) (base + (S.x (G.src e) : ℂ)))
    (hfull : ∀ (i : I) (a : Γ), W i (base + (a : ℂ)) ≠ 0 →
      ∃ e, kind e = i ∧ S.x (G.src e) = a)
    (c : V) (x : Grid d) (i : I) (a : Γ) (ha : P a - P (S.x c) = x) :
    G.flux (fun v => P (S.x v) - P (S.x c)) kind z x i =
      ∑' l : period P, W i (base + (a:ℂ) + (l:ℂ)) := by
  let term (e : E) :=
    if P (S.x (G.src e)) - P (S.x c) = x ∧ kind e = i then z e else 0
  let value (l : period P) := W i (base + (a:ℂ) + (l:ℂ))
  have hs (e : Function.support term) :
      P (S.x (G.src e.val)) - P (S.x c) = x ∧ kind e.val = i := by
    by_contra hn
    exact e.property (ite_eq_right hn)
  have hk (e : Function.support term) : S.x (G.src e.val) - a ∈ P.ker := by
    change P (S.x (G.src e.val) - a) = 0
    rw [map_sub,sub_eq_zero]
    exact sub_left_inj.mp ((hs e).1.trans ha.symm)
  let tag : Function.support term → period P := fun e =>
    ⟨((S.x (G.src e.val) - a : Γ):ℂ), AddSubgroup.mem_map.mpr ⟨_,hk e,rfl⟩⟩
  change (∑' e, term e) = ∑' l, value l
  symm
  apply tsum_eq_tsum_of_ne_zero_bij tag
  · intro e f he
    have hd : S.x (G.src e.val) - a = S.x (G.src f.val) - a :=
      Subtype.ext (congrArg (fun l : period P => (l:ℂ)) he)
    exact Subtype.ext (hinj _ _ ((hs e).2.trans (hs f).2.symm) (sub_left_inj.mp hd))
  · intro l hl
    obtain ⟨b,hb,hbl⟩ := AddSubgroup.mem_map.mp l.property
    change P b = 0 at hb
    change (b : ℂ) = (l : ℂ) at hbl
    have hn : W i (base + ((a+b : Γ):ℂ)) ≠ 0 := by
      rw [AddSubgroup.coe_add, ← add_assoc, hbl]
      exact hl
    obtain ⟨e,he,hx⟩ := hfull i (a+b) hn
    have htest : P (S.x (G.src e)) - P (S.x c) = x ∧ kind e = i := by
      rw [hx,map_add,hb,add_zero]
      exact ⟨ha,he⟩
    have hmem : e ∈ Function.support term := by
      rw [Function.mem_support]
      unfold term
      rw [ite_eq_left htest,hz,he,hx]
      exact hn
    refine ⟨⟨e,hmem⟩,Subtype.ext ?_⟩
    change ((S.x (G.src e) - a : Γ):ℂ) = (l:ℂ)
    rw [hx,add_sub_cancel_left,hbl]
  · intro e
    change W i (base + (a:ℂ) + ((S.x (G.src e.val) - a : Γ):ℂ)) = term e.val
    unfold term
    rw [ite_eq_left (hs e),hz,(hs e).2,AddSubgroup.coe_sub]
    congr 1
    abel

/-- The base point and the centre of the rooted coordinate chart contribute
exactly one translation to the argument on the torus. -/
theorem flux (S : Lattice.Component G P Q R D K) (hp : Function.Surjective P)
    (τ : Grid d →+ ℂ ⧸ period P)
    (hτ : ∀ a : Γ, τ (P a) = QuotientAddGroup.mk (a : ℂ))
    (kind : E → I) (z : E → ℝ) (base : ℂ) (W : I → ℂ → ℝ)
    (H : I → ℂ ⧸ period P → ℝ)
    (hinj : ∀ e f, kind e = kind f → S.x (G.src e) = S.x (G.src f) → e = f)
    (hz : ∀ e, z e = W (kind e) (base + (S.x (G.src e) : ℂ)))
    (hfull : ∀ (i : I) (a : Γ), W i (base + (a : ℂ)) ≠ 0 →
      ∃ e, kind e = i ∧ S.x (G.src e) = a)
    (hH : ∀ (i : I) (u : ℂ), H i (QuotientAddGroup.mk u) =
      ∑' l : period P, W i (u + (l : ℂ)))
    (c : V) (x : Grid d) (i : I) :
    G.flux (fun v => P (S.x v) - P (S.x c)) kind z x i =
      H i (QuotientAddGroup.mk (base + (S.x c : ℂ)) + τ x) := by
  obtain ⟨b,rfl⟩ := hp x
  rw [hτ b,← QuotientAddGroup.mk_add,hH,add_assoc base,← AddSubgroup.coe_add]
  exact flux_rep S kind z base W hinj hz hfull c (P b) i (S.x c+b)
    (by rw [map_add,add_sub_cancel_left])

theorem displacement (S : Lattice.Component G P Q R D K) (kind : E → I) (v : I → Γ)
    (hv : ∀ e, S.x (G.dst e) - S.x (G.src e) = v (kind e)) (c : V) (e : E) :
    (P (S.x (G.dst e)) - P (S.x c)) - (P (S.x (G.src e)) - P (S.x c)) =
      P (v (kind e)) := by
  rw [sub_sub_sub_cancel_right,← map_sub,hv]

theorem shift (S : Lattice.Component G P Q R D K) (kind : E → I) (v : I → Γ)
    (hv : ∀ e, S.x (G.dst e) - S.x (G.src e) = v (kind e)) (c : V) (e : E) :
    P (S.x (G.dst e)) - P (S.x c) =
      (P (S.x (G.src e)) - P (S.x c)) + P (v (kind e)) := by
  rw [← displacement S kind v hv c e]
  abel

end Rounding.Fold
