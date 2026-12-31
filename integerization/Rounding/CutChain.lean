module

public import Rounding.Cut
public import Rounding.Transit

@[expose] public section

/-! Testing an edge chain against the indicator of a cut gives a
nonzero crossing term. For nearby endpoints the source is in the
tightened band, as required by the core expansion theorem. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E} {S : Finset E} {w : E → ℝ} {x y : V}

/-- A signed chain across a cut contains a crossing edge in its support. -/
theorem Chain.cross (hw : G.Chain S w x y) {U : Set V} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ S, G.Cross U e ∧ w e ≠ 0 := by
  by_contra h
  let p : V → ℝ := fun v => if v ∈ U then 1 else 0
  have hz (e : E) (he : e ∈ S) : w e * (p (G.dst e) - p (G.src e)) = 0 := by
    by_cases hn : w e = 0
    · rw [hn,zero_mul]
    have heq : G.src e ∈ U ↔ G.dst e ∈ U := by
      by_contra h'
      exact h ⟨e,he,h',hn⟩
    simp only [p,heq,sub_self,mul_zero]
  have hp := hw p
  rw [Finset.sum_eq_zero hz] at hp
  simp [p,hx,hy] at hp

variable (G) {d B L : ℕ} {π : V → Grid d} {q : Finset V} {a : Finset E}

theorem lift_of_chain
    (hbox : q.image π = box (0 : Grid d) L)
    (ha : ∀ e ∈ S, π (G.src e) ∈ box 0 (L+B^2) → e ∈ a)
    (hp : ∀ x ∈ q, ∀ y ∈ q, π y ∈ box (π x) 1 →
      ∃ w, G.Chain S w x y ∧ G.Near S π (π x) (B^2) w)
    (U : Set V) (x : V) (hx : x ∈ q) (y : V) (hy : y ∈ q)
    (hxy : π y ∈ box (π x) 1) (hu : x ∈ U) (hv : y ∉ U) :
    ∃ e ∈ a, G.Cross U e ∧ π (G.src e) ∈ box (π x) (B^2) := by
  obtain ⟨w,hw,hn⟩ := hp x hx y hy hxy
  obtain ⟨e,he,hc,hnz⟩ := hw.cross hu hv
  have hs := (hn e he).2 hnz
  refine ⟨e,ha e he ?_,hc,hs⟩
  rw [mem_box]
  intro k
  have h₁ := mem_box.mp (hbox ▸ Finset.mem_image_of_mem π hx) k
  have h₂ := mem_box.mp hs k
  simp only [abs_le] at h₁ h₂ ⊢
  omega

theorem expansion_of_chain
    (hbox : q.image π = box (0 : Grid d) L)
    (hfib : ∀ z : Grid d, (q.filter (fun x => π x = z)).card ≤ B)
    (ha : ∀ e ∈ S, π (G.src e) ∈ box 0 (L+B^2) → e ∈ a)
    (hp : ∀ x ∈ q, ∀ y ∈ q, π y ∈ box (π x) 1 →
      ∃ w, G.Chain S w x y ∧ G.Near S π (π x) (B^2) w) :
    G.Expansion q a ((cutFactor B d : ℝ) * (2*(L:ℝ)+1)) :=
  G.expansion π q a hbox hfib (G.lift_of_chain hbox ha hp)

end Rounding.Graph
