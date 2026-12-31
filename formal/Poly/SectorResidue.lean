module

public import Poly.SectorResidueRows

@[expose] public section

/-!
# The last four A cycles are impossible

On a triangular lattice the resulting domino equation has no solution.
Along the outer diagonal the first cell must use its vertical predecessor.
That blocks the horizontal predecessor of the next cell. Induction forces
every cell on the diagonal to use its vertical predecessor, including the
last cell, where that predecessor is absent.
-/

noncomputable section
namespace Poly.Lift.Restrict
namespace Residue

private theorem boundary (N : ℕ) (H V : ℕ → ℕ → ℕ)
    (left : ∀ j, H 0 j = 0) (bottom : ∀ i, V i 0 = 0)
    (inside : ∀ i j, i+j ≤ N → H (i+1) j + V i (j+1) ≤ 1)
    (edge : ∀ i j, i+j = N → H i j + V i j = 1) : False := by
  have step (i : ℕ) (hi : i ≤ N) : H i (N-i) = 0 := by
    induction i with
    | zero => exact left _
    | succ i ih =>
      have h₁ := edge i (N-i) (by omega)
      rw [ih (by omega),zero_add] at h₁
      have h₂ := inside i (N-(i+1)) (by omega)
      rw [show N-(i+1)+1 = N-i by omega,h₁] at h₂
      omega
  have ht := step N le_rfl
  rw [Nat.sub_self] at ht
  have h := edge N 0 rfl
  rw [ht,bottom] at h
  omega

private theorem extent {w : ℝ} (hw : 0 < w) :
    ∃ n : ℕ, (n:ℝ)*w < 1 ∧ 1 ≤ ((n:ℝ)+1)*w := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/w)
  have ex : ∃ t : ℕ, 1 ≤ (t:ℝ)*w := ⟨m,((div_lt_iff₀ hw).mp hm).le⟩
  have he := Nat.find_spec ex
  have hz : Nat.find ex ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at he
    linarith
  let n := Nat.find ex - 1
  have h : n+1 = Nat.find ex := by dsimp [n]; omega
  refine ⟨n,lt_of_not_ge (Nat.find_min ex (show n < Nat.find ex by omega)),?_⟩
  rwa [← Nat.cast_succ,Nat.succ_eq_add_one,h]

private theorem board {w : ℝ} (hw : 0 < w) :
    ∃ (N : ℕ) (X : ℕ → ℝ), X 0 < w ∧ (∀ i, 0 ≤ X i) ∧ (∀ i, X (i+1) - w = X i) ∧
      (∀ i j, i+j ≤ N → X i + X j < 1) ∧ (∀ i j, i+j = N → 1-w < X i + X j) := by
  obtain ⟨N,hN,hN'⟩ := extent hw
  let ξ := (1-N*w)/4
  let X (i : ℕ) := ξ + i*w
  have hξ : 0 < ξ := by unfold ξ; linarith
  refine ⟨N,X,?_,?_,?_,?_,?_⟩
  · simp only [X,ξ,Nat.cast_zero]
    linarith
  · intro i
    unfold X
    positivity
  · intro i
    simp only [X,Nat.cast_add,Nat.cast_one]
    ring
  · intro i j hij
    have e : (i:ℝ) + j ≤ N := by exact_mod_cast hij
    unfold X ξ
    linarith [mul_le_mul_of_nonneg_right e hw.le]
  · intro i j hij
    have e : (i:ℝ) + j = N := by exact_mod_cast hij
    unfold X ξ
    linarith [congrArg (· * w) e]

theorem impossible {S : Table} {d : ℕ} {G : Reading} (hr : Readings S d false G)
    (hw : 0 < S.w) {a b : Bool} (h : Rows G S.w a b) : False := by
  obtain ⟨N,X,x₀,hx,step,inside,edge⟩ := board hw
  let H i j := mass G false (X i-S.w) (X j)
  let V i j := mass G true (X j-S.w) (X i)
  have eq (i j) (hij : i+j ≤ N) :
      H (i+1) j + H i j + V i (j+1) + V i j = 1 := by
    unfold H V
    rw [step,step]
    exact domino hr hw h (hx i) (hx j) (inside i j hij) false
  apply boundary N H V
  · intro j
    simp only [H,mass,empty hr (Or.inl (sub_neg.mpr x₀)),add_zero]
  · intro i
    simp only [V,mass,empty hr (Or.inl (sub_neg.mpr x₀)),add_zero]
  · intro i j hij
    have := eq i j hij
    omega
  · intro i j hij
    have he := eq i j hij.le
    have e : H (i+1) j = 0 := by
      simp only [H,step,mass,empty hr (Or.inr (edge i j hij)),add_zero]
    have e' : V i (j+1) = 0 := by
      simp only [V,step,mass,empty hr (Or.inr (edge j i (by rwa [add_comm]))),add_zero]
    rwa [e,e',zero_add,add_zero] at he

end Residue

theorem residue {S : Table} {d : ℕ} {G : Reading} (hr : Readings S d false G)
    (hw : 0 < S.w) (_hh : 2*S.w ≤ 1) (a b : Bool)
    (h : ∀ f p, target false f p →
      rowA G S.w f p firstA (middleA a b) = 1 ∧
      rowA G S.w f p (middleA a b) lastA = 1 ∧
      rowA G S.w f p lastA firstA = 1) : False :=
  Residue.impossible hr hw (a := a) (b := b) h

end Poly.Lift.Restrict
