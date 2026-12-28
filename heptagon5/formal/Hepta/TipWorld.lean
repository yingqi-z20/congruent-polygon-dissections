module
public import Hepta.TipData
public import Hepta.SunCert

@[expose] public section
noncomputable section
namespace Hepta.Tip
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play Sun


def angle (v : Params) (g : ℕ) := v.s+g/7

def within (t : ℝ) := 0≤t ∧ t≤1/7

structure World (A : Chart) where
  v : Params
  D : ℕ → Lamps
  pos : 0<A.m
  bounds : Satisfies v A.rows
  seed : ∀ g, g<A.m → (D g).q ⟨origin,false⟩=1
  same : ∀ g, g<A.m → ∀ p q k, coord v (Sun.diff p q)=(k:ℤ) →
    ∀ b i, (D g).q (supply p b i)=(D g).q (supply q b i)
  mirror : ∀ g, g<A.m → ∀ f, f<A.m → ∀ p q k, coord v (Sun.diff p q)=(k:ℤ) →
    (D g).q ⟨p,true⟩=1 → (D f).q ⟨q,true⟩=1 →
    ∀ n : ℤ, 1/7 < |coord v p+angle v g+angle v f-n|
  reach : ∀ g, g<A.m → ∀ p, (D g).occ p=1 → ∀ q∈A.marks, ∀ k n : ℤ,
    let a := coord v p+angle v g-k
    let b := coord v p+coord v q-n
    ¬ ((within a ∧ within b) ∨ (within (-a) ∧ within (-b)))
  span : ∀ g, g<A.m → ∀ p q, (D g).q ⟨p,false⟩=1 → (D g).q ⟨q,false⟩=1 →
    ∀ k n : ℤ, 0<coord v p-k → coord v q-n<0 → 2/7≤(coord v p-k)-(coord v q-n)
  edge : A.m=3 → ∀ g, g<A.m → ∀ p, (D g).q ⟨p,false⟩=1 →
    ∀ n : ℤ, ¬ (0<(1-g:ℝ)*(coord v p-n) ∧ (1-g:ℝ)*(coord v p-n)<1/14)

namespace World
variable {A : Chart} (W : World A) {C : List Entry} {H : List Row}

def active (a : Entry) := a.g<A.m ∧ (W.D a.g).q a.u=1

def ready (C : List Entry) := ∀ a∈C, W.active a

theorem begin_ready : W.ready A.initial := by
  intro a ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  exact ⟨List.mem_range.mp hg,W.seed g (List.mem_range.mp hg)⟩

theorem useAt (h : W.ready C) (r : ℕ) : W.active (atIdx C r) := by
  unfold atIdx
  cases he : C[r]? with
  | none => exact ⟨W.pos,W.seed _ W.pos⟩
  | some a => exact h _ (List.mem_of_getElem? he)

theorem plus (h : W.ready C) {a : Entry} (ha : W.active a) : W.ready (a::C) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact ha
  exact h _ he

theorem pick (h : W.active a) {i : ℕ} (hi : i<3) (b : Bool) :
    W.active (expand a i b 0) ∨ W.active (expand a i b 1) ∨ W.active (expand a i b 2) := by
  let D := W.D a.g
  rcases D.split _ (D.follows _ h.2 i hi) b with he|he|he
  · exact .inl ⟨h.1,he⟩
  · exact .inr (.inl ⟨h.1,he⟩)
  exact .inr (.inr ⟨h.1,he⟩)

end World
end Hepta.Tip

