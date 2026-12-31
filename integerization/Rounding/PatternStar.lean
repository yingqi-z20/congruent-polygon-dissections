module

public import Rounding.Pattern

@[expose] public section

/-! Finite vertex fibres and incident-edge sets in a component of a layered
translation graph. The layer determines a vertex at a fixed offset and the
edge label determines an edge incident at a fixed vertex. Distinct labels
can still give parallel edges. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} (P : Pattern Γ I S T) (z : ℂ)

private theorem finite_of_label {α β : Type} [Finite β] {U : Set α}
    {f : α → β} (h : Set.InjOn f U) : U.Finite :=
  Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) h Set.finite_univ

private theorem card_of_label {α β : Type} [Fintype β] {s : Finset α}
    {f : α → β} (h : Set.InjOn f ↑s) : s.card ≤ Fintype.card β := by
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) h

private theorem layer_inj (a : Γ) :
    Set.InjOn (fun x : P.V z => x.val.1) {x | x.val.2 = a} := by
  intro x hx y hy h
  exact Subtype.ext (Prod.ext h (Eq.trans hx (Eq.symm hy)))

theorem finite_same [Fintype S] [Fintype T] (a : Γ) :
    {x : P.V z | x.val.2 = a}.Finite :=
  finite_of_label (P.layer_inj z a)

def same [Fintype S] [Fintype T] (a : Γ) : Finset (P.V z) :=
  (P.finite_same z a).toFinset

@[simp] theorem mem_same [Fintype S] [Fintype T] (a : Γ) (x : P.V z) :
    x ∈ P.same z a ↔ x.val.2 = a :=
  Set.Finite.mem_toFinset _

theorem same_card [Fintype S] [Fintype T] (a : Γ) :
    (P.same z a).card ≤ Fintype.card (S ⊕ T) := by
  apply card_of_label (f := fun x => x.val.1)
  exact (P.layer_inj z a).mono (fun x hx => (P.mem_same z a x).mp hx)

private theorem label_inj (v : P.V z) :
    Set.InjOn (fun e : P.E z => e.val.1)
      {e | (P.graph z).src e = v ∨ (P.graph z).dst e = v} := by
  have hpos (e : P.E z) (he : (P.graph z).src e = v ∨ (P.graph z).dst e = v) :
      e.val.2 = if P.side z v then v.val.2 else v.val.2 - P.v e.val.1 := by
    rcases he with rfl | rfl
    · rfl
    · simp [side, graph]
  intro e he a ha h
  change e.val.1 = a.val.1 at h
  refine Subtype.ext (Prod.ext h ?_)
  rw [hpos e he, hpos a ha, h]

theorem finite_star [Fintype I] (v : P.V z) :
    {e | (P.graph z).src e = v ∨ (P.graph z).dst e = v}.Finite :=
  finite_of_label (P.label_inj z v)

def star [Fintype I] (v : P.V z) : Finset (P.E z) :=
  (P.finite_star z v).toFinset

@[simp] theorem mem_star [Fintype I] (v : P.V z) (e : P.E z) :
    e ∈ P.star z v ↔ (P.graph z).src e = v ∨ (P.graph z).dst e = v :=
  Set.Finite.mem_toFinset _

theorem star_inj [Fintype I] (v : P.V z) :
    Set.InjOn (fun e : P.E z => e.val.1) ↑(P.star z v) :=
  (P.label_inj z v).mono (fun e he => (P.mem_star z v e).mp he)

theorem star_card [Fintype I] (v : P.V z) :
    (P.star z v).card ≤ Fintype.card I :=
  card_of_label (P.star_inj z v)

structure UnitFlow [Fintype I] (D : Set ℂ) (f : I → ℂ → ℝ) : Prop where
  illegal : ∀ i x, x ∈ D → x ∉ P.legal i → f i x = 0
  source : ∀ s x, x ∈ D → x ∈ P.source s → (∑ i, if P.src i = s then f i x else 0) = 1
  target : ∀ t y, y ∈ D → y ∈ P.target t →
    (∑ i, if P.dst i = t then f i (y - (P.v i : ℂ)) else 0) = 1

variable [Fintype I]

theorem star_source (s : S) (a : Γ) (ha : z + (a : ℂ) ∈ P.source s) (e : P.E z) :
    e ∈ P.star z ⟨(.inl s,a),ha⟩ ↔ P.src e.val.1 = s ∧ e.val.2 = a := by
  rw [mem_star, Subtype.ext_iff, Subtype.ext_iff]
  simp [graph]

theorem star_target (t : T) (a : Γ) (ha : z + (a : ℂ) ∈ P.target t) (e : P.E z) :
    e ∈ P.star z ⟨(.inr t,a),ha⟩ ↔ P.dst e.val.1 = t ∧ e.val.2 = a - P.v e.val.1 := by
  rw [mem_star, Subtype.ext_iff, Subtype.ext_iff, eq_sub_iff_add_eq]
  simp [graph]

theorem source_sum {f : I → ℂ → ℝ}
    (hzero : ∀ i (a : Γ), z + (a : ℂ) ∉ P.legal i → f i (z + (a : ℂ)) = 0)
    (s : S) (a : Γ) (ha : z + (a : ℂ) ∈ P.source s) :
    ∑ e ∈ P.star z ⟨(.inl s,a),ha⟩, P.flow z f e =
      ∑ i, if P.src i = s then f i (z + (a : ℂ)) else 0 := by
  apply Finset.sum_of_injOn (fun e => e.val.1) (P.star_inj z _) (fun _ _ => Finset.mem_univ _)
  · intro i _ hi
    split
    · rename_i h
      apply hzero
      intro hx
      exact hi ⟨⟨(i,a),hx⟩, (P.star_source z s a ha _).mpr ⟨h,rfl⟩, rfl⟩
    · rfl
  · intro e he
    obtain ⟨hs,he'⟩ := (P.star_source z s a ha e).mp he
    simp only [flow, hs, he', ite_eq_left]

theorem target_sum {f : I → ℂ → ℝ}
    (hzero : ∀ i (a : Γ), z + (a : ℂ) ∉ P.legal i → f i (z + (a : ℂ)) = 0)
    (t : T) (a : Γ) (ha : z + (a : ℂ) ∈ P.target t) :
    ∑ e ∈ P.star z ⟨(.inr t,a),ha⟩, P.flow z f e =
      ∑ i, if P.dst i = t then f i (z + (a : ℂ) - (P.v i : ℂ)) else 0 := by
  have hpos (i : I) : z + ((a - P.v i : Γ) : ℂ) = z + (a : ℂ) - (P.v i : ℂ) := by
    rw [AddSubgroup.coe_sub, add_sub_assoc]
  apply Finset.sum_of_injOn (fun e => e.val.1) (P.star_inj z _) (fun _ _ => Finset.mem_univ _)
  · intro i _ hi
    split
    · rename_i h
      rw [← hpos i]
      apply hzero
      intro hx
      exact hi ⟨⟨(i,a-P.v i),hx⟩, (P.star_target z t a ha _).mpr ⟨h,rfl⟩, rfl⟩
    · rfl
  · intro e he
    obtain ⟨ht,he'⟩ := (P.star_target z t a ha e).mp he
    simp only [flow, ht, he', hpos, ite_eq_left]

/-- Extension by zero off the legal sets lets us use the original label
sums, including at a target where the start is shifted backwards. -/
theorem unit {D : Set ℂ} {f : I → ℂ → ℝ} (hD : ∀ a : Γ, z + (a : ℂ) ∈ D)
    (hf : P.UnitFlow D f) (v : P.V z) : ∑ e ∈ P.star z v, P.flow z f e = 1 := by
  have hzero (i : I) (a : Γ) : z + (a : ℂ) ∉ P.legal i → f i (z + (a : ℂ)) = 0 :=
    hf.illegal i _ (hD a)
  rcases v with ⟨⟨s | t,a⟩,ha⟩
  · exact (P.source_sum z hzero s a ha).trans (hf.source s _ (hD a) ha)
  · exact (P.target_sum z hzero t a ha).trans (hf.target t _ (hD a) ha)

end Rounding.Pattern
