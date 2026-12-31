module

public import Rounding.RouteData

@[expose] public section

/-! An oriented passage along a path contributes one unit at the two
endpoints. Intermediate occurrences cancel even for a walk with repetitions. -/

noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type}

namespace RouteLocal
variable [Fintype I] {z : ℂ} {P : Pattern Γ I S T} {x y w : P.V z} {r : Finset Γ}
    {u v : I → Γ → ℤ} {m k : ℕ}

def hit (x : P.V z) (j : S ⊕ T) (a : Γ) : ℤ := if x.val = (j,a) then 1 else 0

/-- For arbitrary endpoints, the incoming and outgoing sums have opposite signs. -/
structure Current (r : Finset Γ) (x y : P.V z) (u : I → Γ → ℤ) : Prop where
  support : ∀ i a, u i a ≠ 0 → a ∈ r ∧ z + (a : ℂ) ∈ P.legal i
  out : ∀ s a, (∑ i, if P.src i = s then u i a else 0) =
    hit x (.inl s) a - hit y (.inl s) a
  inp : ∀ t a, (∑ i, if P.dst i = t then u i (a - P.v i) else 0) =
    hit y (.inr t) a - hit x (.inr t) a

theorem nil (r : Finset Γ) (x : P.V z) : Current r x x (fun _ _ => 0) := by
  constructor <;> simp

theorem Current.append (h : Current r x y u) (h' : Current r y w v) :
    Current r x w (fun i a => u i a + v i a) := by
  constructor
  · intro i a ha
    by_cases hu : u i a = 0
    · exact h'.support _ _ (by simpa only [hu,zero_add] using ha)
    · exact h.support _ _ hu
  · intro s a
    simp only [ite_add_zero,Finset.sum_add_distrib,h.out,h'.out]
    abel
  · intro t a
    simp only [ite_add_zero,Finset.sum_add_distrib,h.inp,h'.inp]
    abel

theorem Current.reverse (h : Current r x y u) : Current r y x (fun i a => -(u i a)) := by
  have neg (p : Prop) [Decidable p] (b : ℤ) :
      (if p then -b else 0) = -(if p then b else 0) := by split <;> simp
  constructor
  · exact fun i a ha => h.support _ _ (neg_ne_zero.mp ha)
  · intro s a
    simp only [neg,Finset.sum_neg_distrib,h.out,neg_sub]
  · intro t a
    simp only [neg,Finset.sum_neg_distrib,h.inp,neg_sub]

/-- The displacement of an edge is always recorded at its reference source. -/
def unit (e : P.E z) (i : I) (a : Γ) : ℤ :=
  if i = e.val.1 then if e.val.2 = a then 1 else 0 else 0

theorem edge (e : P.E z) (he : e.val.2 ∈ r) :
    Current r ((P.graph z).src e) ((P.graph z).dst e) (unit e) := by
  constructor
  · intro i a ha
    unfold unit at ha
    split_ifs at ha with hi hx <;> try contradiction
    subst i
    subst a
    exact ⟨he,e.property⟩
  · intro s a
    rw [Finset.sum_eq_single_of_mem e.val.1 (Finset.mem_univ _)]
    · simp [unit,hit,graph,ite_and]
    · intro i _ hi
      simp [unit,hi]
  · intro t a
    rw [Finset.sum_eq_single_of_mem e.val.1 (Finset.mem_univ _)]
    · simp [unit,hit,graph,ite_and,eq_sub_iff_add_eq]
    · intro i _ hi
      simp [unit,hi]

theorem of_link (hm : x.val.2 ∈ P.steps m) (h : (P.graph z).Link x y k) :
    ∃ u, Current (P.steps (m+k)) x y u := by
  induction k generalizing m x with
  | zero =>
    rw [Graph.Link] at h
    subst y
    exact ⟨_,nil _ x⟩
  | succ k ih =>
    rw [Graph.Link] at h
    rw [show m + (k+1) = m+1+k by omega]
    rcases h with rfl|⟨e,⟨rfl,ht⟩|⟨rfl,ht⟩⟩
    · exact ⟨_,nil _ _⟩
    · change e.val.2 ∈ P.steps m at hm
      obtain ⟨v,hv⟩ := ih (x := (P.graph z).dst e) (add_mem_steps hm e.val.1) ht
      have he := edge e (P.steps_mono (show m ≤ m+1+k by omega) hm)
      exact ⟨_,he.append hv⟩
    · change e.val.2 + P.v e.val.1 ∈ P.steps m at hm
      have ha := sub_mem_steps hm e.val.1
      rw [add_sub_cancel_right] at ha
      obtain ⟨v,hv⟩ := ih (x := (P.graph z).src e) ha ht
      have he := edge e (P.steps_mono (show m+1 ≤ m+1+k by omega) ha)
      exact ⟨_,he.reverse.append hv⟩

end RouteLocal

theorem local_current (P : Pattern Γ I S T) [Fintype I] {z : ℂ} {k : ℕ} {s : S} {t : T} {b : Γ}
    {x y : P.V z} (hx : x.val = (.inl s,0)) (hy : y.val = (.inr t,b))
    (hp : (P.graph z).Link x y k) : ∃ u, P.LocalCurrent (P.steps k) z s t b u := by
  obtain ⟨u,hu⟩ := RouteLocal.of_link (m := 0) (by rw [hx]; exact P.zero_mem_steps _) hp
  rw [zero_add] at hu
  refine ⟨u,hu.support,?_,?_⟩
  · intro s' a
    rw [hu.out]
    simp [RouteLocal.hit,hx,hy,eq_comm]
  · intro t' a
    rw [hu.inp]
    simp [RouteLocal.hit,hx,hy,eq_comm]

end Rounding.Pattern
