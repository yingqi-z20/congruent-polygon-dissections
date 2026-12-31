module

public import Rounding.Transit

@[expose] public section

/-! Short undirected connections, with signed edge counts in the fixed
reference orientation. The proof works for parallel edges and loops. -/

noncomputable section
namespace Rounding.Graph

open scoped Classical

variable {V E : Type} {d : ℕ}

/-- At most `n` edges, each traversed in either direction. -/
def Link (G : Graph V E) : V → V → ℕ → Prop
  | x, y, 0 => x = y
  | x, y, n + 1 => x = y ∨ ∃ e : E,
    (G.src e = x ∧ Link G (G.dst e) y n) ∨
    (G.dst e = x ∧ Link G (G.src e) y n)

variable {G : Graph V E} {x y : V} {n B : ℕ}

theorem Link.refl (G : Graph V E) (x : V) (n : ℕ) : G.Link x x n := by
  cases n <;> simp [Link]

private theorem join_box {x y z : Grid d} {m n : ℕ} (hy : y ∈ box x m) (hz : z ∈ box y n) :
    z ∈ box x (m + n) := by
  apply mem_box.mpr
  intro i
  have ht := abs_sub_le (z i) (y i) (x i)
  have h1 := mem_box.mp hy i
  have h2 := mem_box.mp hz i
  omega

private theorem first_step (π : V → Grid d)
    (hspan : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B)
    (h : G.Link x y (n + 1)) (hne : x ≠ y) :
    ∃ (e : E) (z : V) (σ : ℝ), G.Link z y n ∧ π z ∈ box (π x) B ∧
      π (G.src e) ∈ box (π x) B ∧ |σ| = 1 ∧
      ∀ p : V → ℝ, σ * (p (G.dst e) - p (G.src e)) = p z - p x := by
  rw [Link] at h
  obtain ⟨e, (⟨rfl, h'⟩ | ⟨rfl, h'⟩)⟩ := h.resolve_left hne
  · exact ⟨e, G.dst e, 1, h', hspan e, by simp, abs_one, by simp⟩
  · have hr : π (G.src e) ∈ box (π (G.dst e)) B :=
      mem_box.mpr fun i => by rw [abs_sub_comm]; exact mem_box.mp (hspan e) i
    exact ⟨e, G.src e, -1, h', hr, hr, by simp, by simp⟩

private theorem chain_induction (S : Finset E) (π : V → Grid d)
    (hspan : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B)
    (h : G.Link x y n)
    (hS : ∀ e, π (G.src e) ∈ box (π x) (B*n) → e ∈ S) :
    ∃ w, G.Chain S w x y ∧ ∀ a ∈ S, |w a| ≤ (n : ℝ) ∧
      (w a ≠ 0 → π (G.src a) ∈ box (π x) (B*n)) := by
  induction n generalizing x with
  | zero =>
    rw [Link] at h
    subst x
    exact ⟨fun _ => 0, by simp [Chain], by simp⟩
  | succ n ih =>
    by_cases hxy : x = y
    · subst x
      exact ⟨fun _ => 0, by simp [Chain], by intro a _; simp; positivity⟩
    obtain ⟨e, z, σ, hz, hm, he, hσ, hp⟩ := first_step π hspan h hxy
    have inc {u : Grid d} (hu : u ∈ box (π z) (B*n)) :
        u ∈ box (π x) (B*(n+1)) := by
      rw [Nat.mul_succ, add_comm]
      exact join_box hm hu
    have he' : π (G.src e) ∈ box (π x) (B*(n+1)) := by
      rw [Nat.mul_succ, add_comm]
      exact join_box he (by simp; intro i; positivity)
    obtain ⟨v, hv, hs⟩ := ih hz (fun a ha => hS a (inc ha))
    refine ⟨fun a => (if a = e then σ else 0) + v a, ?_, ?_⟩
    · intro p
      simp only [add_mul, Finset.sum_add_distrib, hv p]
      rw [Finset.sum_eq_single_of_mem e (hS e he')]
      · rw [ite_eq_left rfl, hp]
        ring
      · intro a _ ha
        simp [ha]
    · intro a ha
      obtain ⟨hva, hloc⟩ := hs a ha
      constructor
      · refine (abs_add_le _ _).trans ?_
        rw [Nat.cast_succ]
        split
        · rw [hσ, add_comm]
          exact add_le_add_left hva _
        · rw [abs_zero, zero_add]
          exact hva.trans (le_add_of_nonneg_right zero_le_one)
      · intro hw
        by_cases hae : a = e
        · exact hae.symm ▸ he'
        · apply inc
          apply hloc
          simpa [hae] using hw

theorem Link.chain (h : G.Link x y B) (S : Finset E) (π : V → Grid d)
    (hspan : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B)
    (hS : ∀ e, π (G.src e) ∈ box (π x) (B^2) → e ∈ S) :
    ∃ w, G.Chain S w x y ∧ ∀ a ∈ S, |w a| ≤ (B : ℝ) ∧
      (w a ≠ 0 → π (G.src a) ∈ box (π x) (B^2)) := by
  rw [sq] at hS ⊢
  exact chain_induction S π hspan h hS

end Rounding.Graph
