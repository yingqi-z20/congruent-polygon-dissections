module

public import Rounding.Rule

@[expose] public section
/-! Edge and endpoint labels are injective on every window. -/
noncomputable section
namespace Rounding.Atlas
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B C L i m n : ℕ} {A : Atlas G d B}
  {t : Labels V E B C} {p : Size} {c : V} {e : E}

theorem edges_mono (A : Atlas G d B) (c : V) (h : m ≤ n) :
    A.edges c m ⊆ A.edges c n := by
  intro e he
  rw [mem_edges,mem_box] at he ⊢
  exact fun j => (he j).trans (Int.ofNat_le.mpr h)

theorem ends_bound (hm : m ≤ outer B L) {x : V} (hx : x ∈ G.ends (A.edges c m)) :
    A.ρ c x ≤ B*(outer B L+1)+1 := by
  have h (e : E) (he : e ∈ A.edges c m) : A.ρ c (G.src e) ≤ B*(outer B L+1) :=
    A.geom.expanded ((A.mem_edges ..).mp (A.edges_mono c hm he))
  rcases hx with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
  · exact (h e he).trans (Nat.le_succ _)
  · exact (A.geom.tri _ (G.src e) _).trans (Nat.add_le_add (h e he) (A.hop e))

theorem Proper.ends_inj (h : A.Proper t L) (hL : B ≤ L) (c : V) (hm : m ≤ outer B L) :
    Set.InjOn t.temp (G.ends (A.edges c m)) := by
  intro x hx y hy ht
  apply h.paint x y _ ht
  refine (A.geom.tri x c y).trans ?_
  rw [A.geom.symm x c]
  refine (Nat.add_le_add (ends_bound hm hx) (ends_bound hm hy)).trans ?_
  unfold outer Cover.conflict
  linarith [A.geom.pos,(A.geom.scale hL).2]

theorem Proper.edge_inj (h : A.Proper t L) (hL : B ≤ L) (c : V) (hm : m ≤ outer B L) :
    Set.InjOn (t.edge G) (A.edges c m : Set E) := by
  intro x hx y hy he
  have hu := h.ends_inj hL c hm
  exact h.ports _ _ (hu (.inl ⟨x,hx,rfl⟩) (.inl ⟨y,hy,rfl⟩) (congrArg Prod.fst he))
    (congrArg Prod.snd he)

theorem Proper.unique (h : A.Proper t L) (hL : B ≤ L) {c' : V}
    (hc : A.active t L i c) (hc' : A.active t L i c')
    (he : e ∈ A.edges c (outer B L)) (he' : e ∈ A.edges c' (outer B L)) : c = c' := by
  obtain ⟨j,hj,hc⟩ := hc
  obtain ⟨k,hk,hc'⟩ := hc'
  obtain rfl : j = k := Fin.ext (hj.trans hk.symm)
  by_contra hne
  have ht := (Cover.valid A.geom hL h.paint).apart c c' j hc hc' hne _
    _ ((A.mem_edges ..).mp he) ((A.mem_edges ..).mp he')
  rw [A.geom.refl] at ht
  omega

theorem Proper.batch_eq (h : A.Proper t L) (hL : B ≤ L) (f : E → ℝ)
    (hp : core B L + p.w ≤ outer B L) (hc : A.active t L i c)
    (he : e ∈ A.edges c (core B L + p.w)) :
    A.batch t L i p f e = A.optimize t L p f c e := by
  unfold batch
  split
  · next hact =>
    obtain ⟨hc',he'⟩ := hact.choose_spec
    have heq := h.unique hL hc' hc (A.edges_mono _ hp he') (A.edges_mono _ hp he)
    rw [heq]
  · next hn => exact False.elim (hn ⟨c,hc,he⟩)

theorem batch_off (f : E → ℝ) (he : ¬∃ c, A.active t L i c ∧ e ∈ A.edges c (core B L+p.w)) :
    A.batch t L i p f e = f e := by
  exact dite_eq_right he
end Rounding.Atlas
