module

public import Rounding.Conservation

@[expose] public section

/-! Simultaneous updates in all windows of one colour. The auxiliary
real changes may be chosen independently from the output rule. -/
noncomputable section
namespace Rounding
open scoped Classical
open Graph

def newRadius (B d : ℕ) : ℕ := B * (B * (shiftRadius B d + 1))

namespace Atlas
variable {V E : Type} {G : Graph V E} {d B C L R i : ℕ} {p : Size} {c : V}
  {A : Atlas G d B} {t : Labels V E B C} {ε M M' : ℝ}
  {f g : E → ℝ}

theorem Proper.disjoint (ht : A.Proper t L) (hL : B ≤ L) (i : ℕ) :
    {c | A.active t L i c}.PairwiseDisjoint (fun c => A.edges c (outer B L)) := by
  intro c hc c' hc' hne
  exact Finset.disjoint_left.mpr fun _ he he' => hne (ht.unique hL hc hc' he he')

theorem Proper.batch_full (ht : A.Proper t L) (hL : B ≤ L)
    (hp : core B L + p.w ≤ outer B L) (f : E → ℝ) (hc : A.active t L i c)
    (e : E) (he : e ∈ A.edges c (outer B L)) :
    A.batch t L i p f e = A.optimize t L p f c e := by
  by_cases hx : e ∈ A.edges c (core B L + p.w)
  · exact ht.batch_eq hL f hp hc hx
  have hnone : ¬∃ c', A.active t L i c' ∧ e ∈ A.edges c' (core B L + p.w) := by
    rintro ⟨c',hc',he'⟩
    obtain rfl := ht.unique hL hc hc' he (A.edges_mono c' hp he')
    exact hx he'
  rw [batch_off f hnone]
  exact (G.chooseFlow_off _ _ _ _ _ _ _ hx).symm

theorem batch_outside (hp : core B L + p.w ≤ outer B L) (f : E → ℝ) (e : E)
    (h : ∀ c, A.active t L i c → e ∉ A.edges c (outer B L)) :
    A.batch t L i p f e = f e :=
  batch_off f fun ⟨c,hc,he⟩ => h c hc (A.edges_mono _ hp he)

structure Progress (A : Atlas G d B) (t : Labels V E B C) (L i : ℕ) (f F : E → ℝ) : Prop where
  bounded : Bounded B F
  keep : ∀ e, bit (f e) → bit (F e)
  tight : ∀ c, A.active t L i c → ∀ e ∈ A.edges c (core B L), bit (F e)
  conserves : A.Conserved (F-f)

theorem progress (ht : A.Proper t L) (hL : B ≤ L) (hp : core B L+p.w ≤ outer B L)
    (hf : Bounded B f) (hu : ∀ c, A.Updated L p ε c f (A.optimize t L p f c)) (i : ℕ) :
    A.Progress t L i f (A.batch t L i p f) := by
  let F := A.batch t L i p f
  have hfull (c) (hc : A.active t L i c) := ht.batch_full hL hp f hc
  have hoff (e) (he : ¬ ∃ c, A.active t L i c ∧ e ∈ A.edges c (outer B L)) :
      F e = f e := batch_outside hp f e fun c hc h => he ⟨c,hc,h⟩
  constructor
  · intro e
    by_cases he : ∃ c, A.active t L i c ∧ e ∈ A.edges c (outer B L)
    · obtain ⟨c,hc,hm⟩ := he
      rw [hfull c hc e hm]
      exact (hu c).bounded e
    · change (∃ n : ℤ, F e = n) ∧ |F e| ≤ (B:ℝ)
      rw [hoff e he]
      exact hf e
  · intro e hb
    by_cases he : ∃ c, A.active t L i c ∧ e ∈ A.edges c (outer B L)
    · obtain ⟨c,hc,hm⟩ := he
      rw [hfull c hc e hm]
      exact (hu c).keep e hb
    · change bit (F e)
      rwa [hoff e he]
  · intro c hc e he
    rw [hfull c hc _ (A.edges_mono c ((Nat.le_add_right ..).trans hp) he)]
    exact (hu c).tight e he
  · refine (A.local_of_disjoint _ _ (F-f) (ht.disjoint hL i) (R := 2*outer B L)
      (M := 2*(B:ℝ)) ?_ ?_ (by positivity)).conserved
    · intro c hc
      exact ((hu c).full hf hp).congr fun e he => by rw [Pi.sub_apply,Pi.sub_apply,
        show F e = _ from hfull c hc e he]
    · intro e he
      exact sub_eq_zero.mpr (batch_outside hp f e he)

/-- Paste only the real remainders. Disjointness applies to the larger
boxes, so there is no loss in either the norm or the congestion bound. -/
theorem batch_error (ht : A.Proper t L) (hL : B ≤ L) (hp : core B L+p.w ≤ outer B L)
    (hε : 0 < ε) (hu : ∀ c, A.Updated L p ε c f (A.optimize t L p f c)) (i : ℕ) :
    ∃ u : E → ℝ, (∀ e, |u e| ≤ ε) ∧
      A.Local (newRadius B d) (charge d B p) (A.batch t L i p f - f - u) := by
  choose u hsmall hpack using fun c => (hu c).remainder
  let hit (e : E) := ∃ c, A.active t L i c ∧ e ∈ A.edges c (outer B L)
  let w (e : E) := if he : hit e then u he.choose e else 0
  have hw (e : E) (c : V) (hc : A.active t L i c) (hm : e ∈ A.edges c (outer B L)) :
      w e = u c e := by
    have h : hit e := ⟨c,hc,hm⟩
    dsimp only [w]
    rw [dite_eq_left h]
    obtain ⟨hc',hm'⟩ := h.choose_spec
    rw [ht.unique hL hc' hc hm' hm]
  refine ⟨w,?_,A.local_of_disjoint _ _ _ (ht.disjoint hL i) ?_ ?_ (charge_nonneg ..)⟩
  · intro e
    dsimp only [w]
    split
    · next he => exact hsmall he.choose e he.choose_spec.2
    · rw [abs_zero]
      exact hε.le
  · intro c hc
    refine (hpack c).congr ?_
    intro e he
    simp only [Pi.sub_apply, hw e c hc he, ht.batch_full hL hp f hc e he]
  · intro e he
    have h : ¬hit e := fun ⟨c,hc,hm⟩ => he c hc hm
    simp only [w,Pi.sub_apply,batch_outside hp f e he,dite_eq_right h,sub_self]

theorem batch_step (ht : A.Proper t L) (hL : B ≤ L) (hd : 2 ≤ d)
    (hr : newRadius B d ≤ R) (hs : FeasibleSize d B L R p M M' ε)
    (hf : Bounded B f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : Interior (δ+ε) g) (hloc : A.Local R M (f-g)) (i : ℕ) :
    A.Progress t L i f (A.batch t L i p f) ∧
      ∃ g', Interior δ g' ∧ A.Local R M' (A.batch t L i p f - g') := by
  obtain ⟨H,n,ℓ,η,a,h⟩ := hs
  have hg' : Interior ε g := by
    intro e
    obtain ⟨h₁,h₂⟩ := hg e
    constructor <;> linarith
  have hu := optimize_update ht hL hd h hf hg' hloc
  obtain ⟨u,hb,hp⟩ := batch_error ht hL h.sub h.margin hu i
  refine ⟨progress ht hL h.sub hf hu i, g+u,?_,?_⟩
  · intro e
    obtain ⟨h₁,h₂⟩ := hg e
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hb e)
    rw [Pi.add_apply]
    constructor <;> linarith
  · apply ((hloc.add (hp.mono hr le_rfl)).mono le_rfl h.next).congr
    intro e
    simp only [Pi.add_apply,Pi.sub_apply]
    ring

end Atlas
end Rounding
