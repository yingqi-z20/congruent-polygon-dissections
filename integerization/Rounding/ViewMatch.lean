module

public import Rounding.ViewBasic
public import Rounding.Separation

@[expose] public section

/-! Equality of a pair of views transports a complete labelled local
optimization, including the failure case. -/

noncomputable section
namespace Rounding.Atlas
open scoped Classical
variable {V E V' E' X : Type} {G : Graph V E} {G' : Graph V' E'}
  {d B C L i : ℕ} {A : Atlas G d B} {A' : Atlas G' d B}
  {t : Labels V E B C} {t' : Labels V' E' B C}
  {e : E} {e' : E'} {c : V} {c' : V'} {p : Size}
  {v : E → X} {v' : E' → X}

theorem scene_nonempty :
    (A.scene t L i p v e).Nonempty ↔
      ∃ c, A.active t L i c ∧ e ∈ A.edges c (core B L + p.w) := by
  constructor
  · rintro ⟨_, c, hc, he, _⟩
    exact ⟨c, hc, he⟩
  · rintro ⟨c, hc, he⟩
    exact ⟨_, c, hc, he, e, he, rfl⟩

private theorem scene_pair (h' : A'.Proper t' L) (hL : B ≤ L)
    (hp : core B L + p.w ≤ outer B L)
    (hc : A.active t L i c) (he : e ∈ A.edges c (core B L + p.w))
    (hc' : A'.active t' L i c') (he' : e' ∈ A'.edges c' (core B L + p.w))
    (hs : A.scene t L i p v e = A'.scene t' L i p v' e')
    (a : E) (ha : a ∈ A.edges c (core B L + p.w)) :
    ∃ a' ∈ A'.edges c' (core B L + p.w),
      A.viewEntry t v c a = A'.viewEntry t' v' c' a' := by
  have hm : A.viewEntry t v c a ∈ A.scene t L i p v e := ⟨c, hc, he, a, ha, rfl⟩
  rw [hs] at hm
  obtain ⟨b, hb, heb, a', ha', hr⟩ := hm
  obtain rfl := h'.unique hL hb hc' (A'.edges_mono _ hp heb) (A'.edges_mono _ hp he')
  exact ⟨a', ha', hr.symm⟩

private theorem scene_subset (h' : A'.Proper t' L) (hL : B ≤ L)
    (hp : core B L + p.w ≤ outer B L)
    (hc : A.active t L i c) (he : e ∈ A.edges c (core B L + p.w))
    (hc' : A'.active t' L i c') (he' : e' ∈ A'.edges c' (core B L + p.w))
    (hs : A.scene t L i p v e = A'.scene t' L i p v' e') :
    t.edge G '' (A.edges c (core B L + p.w) : Set E) ⊆
      t'.edge G' '' (A'.edges c' (core B L + p.w) : Set E') := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨a', ha', hr⟩ := scene_pair h' hL hp hc he hc' he' hs a ha
  exact ⟨a', ha', congrArg (fun r => r.2.1) hr.symm⟩

/-- An abstract readout of old views is enough to determine the two
optimizations at corresponding edges. -/
private theorem optimize_congr {f : E → ℝ} {f' : E' → ℝ}
    (h : A.Proper t L) (h' : A'.Proper t' L) (hL : B ≤ L)
    (hp : core B L + p.w ≤ outer B L)
    (hc : A.active t L i c) (he : e ∈ A.edges c (core B L + p.w))
    (hc' : A'.active t' L i c') (he' : e' ∈ A'.edges c' (core B L + p.w))
    (ht : t.edge G e = t'.edge G' e')
    (hs : A.scene t L i p v e = A'.scene t' L i p v' e')
    (hf : ∀ a a', v a = v' a' → f a = f' a') :
    A.optimize t L p f c e = A'.optimize t' L p f' c' e' := by
  have hset := Set.Subset.antisymm (scene_subset h' hL hp hc he hc' he' hs)
    (scene_subset h hL hp hc' he' hc he hs.symm)
  unfold optimize
  refine Graph.chooseFlow_congr (h.edge_inj hL c hp) (h'.edge_inj hL c' hp)
    hset (h.ends_inj hL c hp) (h'.ends_inj hL c' hp) ?_ e he e' he' ht
  intro a ha a' ha' hk
  obtain ⟨b', hb', hr⟩ := scene_pair h' hL hp hc he hc' he' hs a ha
  have hkey : t.edge G a = t'.edge G' b' := congrArg (fun r => r.2.1) hr
  obtain rfl := h'.edge_inj hL c' hp hb' ha' (hkey.symm.trans hk)
  simp only [viewEntry, Prod.mk.injEq] at hr
  obtain ⟨_, _, hd, hs₁, hs₂, hv⟩ := hr
  have heq := hf _ _ hv
  refine ⟨congrArg Prod.fst hk, hd, heq, ?_, ?_, ?_⟩
  · simp only [Graph.lower, mem_edges, hs₁, heq]
  · simp only [Graph.upper, mem_edges, hs₁, heq]
  · intro j _
    simp only [Graph.measure, Graph.inner, mem_verts, Graph.fullMeasure, hs₁, hs₂]

theorem batch_congr {f : E → ℝ} {f' : E' → ℝ}
    (h : A.Proper t L) (h' : A'.Proper t' L) (hL : B ≤ L)
    (hp : core B L + p.w ≤ outer B L)
    (hv : v e = v' e') (ht : t.edge G e = t'.edge G' e')
    (hs : A.scene t L i p v e = A'.scene t' L i p v' e')
    (hf : ∀ a a', v a = v' a' → f a = f' a') :
    A.batch t L i p f e = A'.batch t' L i p f' e' := by
  have hne := congrArg Set.Nonempty hs
  rw [scene_nonempty, scene_nonempty] at hne
  by_cases hn : ∃ c, A.active t L i c ∧ e ∈ A.edges c (core B L + p.w)
  · obtain ⟨c', hc', he'⟩ := hne.mp hn
    obtain ⟨c, hc, he⟩ := hn
    rw [h.batch_eq hL f hp hc he, h'.batch_eq hL f' hp hc' he']
    exact optimize_congr h h' hL hp hc he hc' he' ht hs hf
  · rw [batch_off f hn, batch_off f' (mt hne.mpr hn)]
    exact hf _ _ hv

/-- At any finite stage, equal views force equal outputs. This compares
different graphs, with arbitrary initial real values and no feasible-flow
hypothesis. -/
theorem run_congr {p : ℕ → Size} {f : E → ℝ} {f' : E' → ℝ}
    (h : A.Proper t L) (h' : A'.Proper t' L) (hL : B ≤ L)
    (hp : ∀ j < i, core B L + (p j).w ≤ outer B L)
    (hv : A.view t L p f i e = A'.view t' L p f' i e') :
    A.run t L p f i e = A'.run t' L p f' i e' := by
  induction i generalizing e e' with
  | zero => exact hv
  | succ i ih =>
    rw [view, view] at hv
    obtain ⟨hv, hpair⟩ := Prod.mk.inj hv
    obtain ⟨ht, hs⟩ := Prod.mk.inj hpair
    rw [run, run]
    refine batch_congr h h' hL (hp i (Nat.lt_succ_self _)) hv ht hs ?_
    exact fun _ _ => ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))

end Rounding.Atlas
