module

public import Mathlib.Data.Int.Basic

@[expose] public section

/-! The three vertex intervals in decidability/五等分的顶点计数.md.
We measure angles in half a vertex spacing. Y is the central interval,
B the interval before the two translations by ±c. Instead of a table of
residues, we use the first and last vertices of the positive side. -/

namespace Poly.FiveCorners

/-- A vertex closer to an interval boundary than half a spacing. -/
def closeEnd (x L : ℤ) : Prop := -6 < 6*x - L ∧ 6*x - L < 6

/-- The interval-counting obstruction. The central half-width is
(6n−2L)/6 and each side half-width is L/6. The argument only needs
the local obstructions at the two ends of the positive side and at the
upper end of the central interval in the L=n case. -/
theorem count (n L c p : ℤ) (hn : 7 ≤ n) (h₃ : n % 3 ≠ 0)
    (hL : L = n ∨ L = 2*n) (hp : 0 ≤ p ∧ p ≤ 1)
    (hc : 0 < c ∧ c < n ∧ c % 2 = 0) (B Y : ℤ → Prop)
    (hb : ∀ x, x % 2 = p → -n ≤ x → x ≤ n → B x → -L < 6*x ∧ 6*x < L)
    (hy : ∀ x, x % 2 = p → 0 ≤ x → x ≤ n → Y x → 6*x < 6*n-2*L)
    (hper : ∀ x, B x → B (x-2*n))
    (hcov : ∀ x, x % 2 = p → Y x ∨ B (x-c) ∨ B (x+c))
    (hside : ∀ x, x % 2 = p → closeEnd (x-c) L ∨ closeEnd (x-c) (-L) →
      Y x ∨ B (x+c))
    (hcenter : L = n → ∀ x, x % 2 = p → 0 ≤ x → x ≤ n →
      closeEnd x (6*n-2*L) → B (x-c) ∨ B (x+c)) : False := by
  let b := 2*((L-1-6*p)/12) + p
  let y := 2*((6*n-2*L-1-6*p)/12) + p
  have hb₀ : b%2 = p ∧ 0 ≤ b ∧ 6*b < L ∧ L ≤ 6*b+12 := by unfold b; omega
  have hy₀ : y%2 = p ∧ 0 ≤ y ∧ 6*y < 6*n-2*L ∧ 6*n-2*L ≤ 6*y+12 := by
    unfold y
    omega
  have right (x : ℤ) (hx : x%2 = p) (hx₀ : 0 ≤ x) (hx₁ : x ≤ n) (h : B (x+c)) :
      x+c ≤ b ∨ 2*n-b ≤ x+c := by
    by_cases hl : x+c ≤ n
    · have := hb (x+c) (by omega) (by omega) hl h
      omega
    · have := hb (x+c-2*n) (by omega) (by omega) (by omega) (hper _ h)
      omega
  have side (x : ℤ) (hx : x%2 = p) (hx₀ : 0 ≤ x) (hx₁ : x ≤ n)
      (h : B (x-c) ∨ B (x+c)) : c-b ≤ x ∧ x ≤ c+b := by
    rcases h with h | h
    · have := hb (x-c) (by omega) (by omega) (by omega) h
      omega
    · have := right x hx hx₀ hx₁ h
      omega
  have mid (x : ℤ) (hx : x%2 = p) (hx₀ : 0 ≤ x) (hx₁ : x ≤ n) (h : Y x) : x ≤ y := by
    have := hy x hx hx₀ hx₁ h
    omega
  -- The last vertex before (or at) the antipodal direction needs a side.
  let N := n - (n-p)%2
  have hN : N%2 = p ∧ n-1 ≤ N ∧ N ≤ n := by unfold N; omega
  have hlast : N ≤ c+b := by
    have hh := (hcov N hN.1).resolve_left (fun h => by
      have := mid N hN.1 (by omega) (by omega) h
      omega)
    exact (side N hN.1 (by omega) (by omega) hh).2
  by_cases h : L-6*b < 6
  · -- Both ends of the side must be covered a second time.
    have far : n ≤ c+b := by
      by_contra he
      have ht : (c+b)%2 = p := by omega
      rcases hside (c+b) ht (.inl (by unfold closeEnd; omega)) with h' | h'
      · have := mid (c+b) ht (by omega) (by omega) h'
        omega
      · have := right (c+b) ht (by omega) (by omega) h'
        omega
    have near : c-b ≤ y := by
      by_contra he
      have ht : (c-b)%2 = p := by omega
      rcases hside (c-b) ht (.inr (by unfold closeEnd; omega)) with h' | h'
      · have := mid (c-b) ht (by omega) (by omega) h'
        omega
      · have := right (c-b) ht (by omega) (by omega) h'
        omega
    omega
  by_cases h' : 6*n-2*L-6*y < 6
  · -- Only the central endpoint is close.
    have hLn : L = n := by omega
    have hm := hcenter hLn y hy₀.1 (by omega) (by omega) (by unfold closeEnd; omega)
    have := side y hy₀.1 (by omega) (by omega) hm
    omega
  -- If neither boundary is close, even ordinary coverage fails at y+2.
  have ht : (y+2)%2 = p := by omega
  have hh := (hcov (y+2) ht).resolve_left (fun h => by
    have := mid (y+2) ht (by omega) (by omega) h
    omega)
  have hs := side (y+2) ht (by omega) (by omega) hh
  have he : n-3 ≤ y+2*b := by omega
  have ht' : L-6*b = 6 := by omega
  have hd : n%3 = 0 := by
    rcases hL with hL | hL
    · have : n = 3*(2*b+2) := by omega
      omega
    · have : n = 3*(b+1) := by omega
      omega
  exact h₃ hd

end Poly.FiveCorners
