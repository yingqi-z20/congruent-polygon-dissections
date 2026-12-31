module

public import Rounding.MetricBasic

@[expose] public section

/-! Composition, reversal and bounds for a link traversed in either orientation. -/

noncomputable section
namespace Rounding
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B : ℕ}

namespace Graph.Link
variable {x y z : V} {m n : ℕ}

theorem edge (e : E) : G.Link (G.src e) (G.dst e) 1 :=
  .inr ⟨e,.inl ⟨rfl,.refl G _ 0⟩⟩

theorem edge_rev (e : E) : G.Link (G.dst e) (G.src e) 1 :=
  .inr ⟨e,.inr ⟨rfl,.refl G _ 0⟩⟩

theorem mono (h : G.Link x y m) (hm : m ≤ n) : G.Link x y n := by
  induction m generalizing x n with
  | zero =>
    rw [Link] at h
    exact h ▸ Link.refl G _ _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Link] at h ⊢
      rcases h with h|⟨e,⟨h,h'⟩|⟨h,h'⟩⟩
      · exact .inl h
      · exact .inr ⟨e,.inl ⟨h,ih h' (by omega)⟩⟩
      · exact .inr ⟨e,.inr ⟨h,ih h' (by omega)⟩⟩

theorem trans (h : G.Link x y m) (h' : G.Link y z n) : G.Link x z (m+n) := by
  induction m generalizing x with
  | zero =>
    rw [Link] at h
    rwa [h,zero_add]
  | succ m ih =>
    rw [Nat.succ_add]
    rw [Link] at h
    rcases h with rfl|⟨e,⟨he,ht⟩|⟨he,ht⟩⟩
    · exact h'.mono (by omega)
    · exact .inr ⟨e,.inl ⟨he,ih ht⟩⟩
    · exact .inr ⟨e,.inr ⟨he,ih ht⟩⟩

theorem symm (h : G.Link x y n) : G.Link y x n := by
  induction n generalizing x with
  | zero =>
    rw [Link] at h ⊢
    exact h.symm
  | succ n ih =>
    rw [Link] at h
    rcases h with rfl|⟨e,⟨rfl,ht⟩|⟨rfl,ht⟩⟩
    · exact .refl _ _ _
    · exact (ih ht).trans (edge_rev e)
    · exact (ih ht).trans (edge e)

/-- Any symmetric triangle distance with edge lengths bounded by B
is bounded by B times the number of steps. -/
theorem bound (h : G.Link x y n) (ρ : V → V → ℕ)
    (h₀ : ∀ x, ρ x x = 0) (hs : ∀ x y, ρ x y = ρ y x)
    (ht : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (he : ∀ e, ρ (G.src e) (G.dst e) ≤ B) : ρ x y ≤ B*n := by
  induction n generalizing x with
  | zero =>
    rw [Link] at h
    rw [h,h₀,mul_zero]
  | succ n ih =>
    rw [Link] at h
    rw [Nat.mul_succ,add_comm]
    rcases h with rfl|⟨e,⟨rfl,h'⟩|⟨rfl,h'⟩⟩
    · rw [h₀]; exact Nat.zero_le _
    · exact (ht _ _ _).trans (Nat.add_le_add (he e) (ih h'))
    · exact (ht _ _ _).trans (Nat.add_le_add ((hs _ _).trans_le (he e)) (ih h'))

theorem grid_bound (h : G.Link x y n) (π : V → Grid d)
    (he : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B) :
    π y ∈ box (π x) (B*n) := by
  apply mem_box.mpr
  intro i
  let δ := fun a b => ((π b) i - (π a) i).natAbs
  have hδ : δ x y ≤ B*n := by
    apply h.bound δ
    · intro a
      simp [δ]
    · intro a b
      unfold δ
      omega
    · intro a b c
      unfold δ
      omega
    · intro e
      apply Int.ofNat_le.mp
      simpa only [δ,Int.natCast_natAbs] using mem_box.mp (he e) i
  simpa only [δ,Int.natCast_natAbs] using Int.ofNat_le.mpr hδ

end Graph.Link

theorem Atlas.le_of_link (A : Atlas G d B) {x y : V} {k : ℕ} (h : G.Link x y k) :
    A.ρ x y ≤ k := by
  simpa only [one_mul] using h.bound A.ρ A.geom.refl A.geom.symm A.geom.tri A.hop

end Rounding
