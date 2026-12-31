module

public import Poly.HexStripParity
public import Poly.HexStripProfile

@[expose] public section

/-! Congruences of the three letter counts in the odd-width branch.
A periodic endpoint test rules out simultaneous divisibility by four
of the two neighboring trace lengths. -/

noncomputable section
namespace Poly.HexStrip.Rows.Lattice

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} (B : Lattice D)

private theorem periodic {N : ℕ} {x y : ℝ}
    (h : (D.M:ℝ) * (y-x) = N) (hn : 4 ∣ N) :
    Int.fract (D.M*y/4) - Int.fract (D.M*x/4) = 0 := by
  obtain ⟨t,rfl⟩ := hn
  push_cast at h
  rw [show D.M*y/4 = D.M*x/4 + (t:ℝ) by linarith,Int.fract_add_natCast,sub_self]

theorem not_both (h : ¬ 8 ∣ k) : ¬ (4 ∣ B.total 1 ∧ 4 ∣ B.total 3) := by
  rintro ⟨h₁,h₃⟩
  let F (x : ℝ) := Int.fract (D.M*x/4)
  have hz (s : R.Pair 0 1) :
      (F (R.hi s 0) - F (R.lo s 0)) * (F (R.hi s 1) - F (R.lo s 1)) = 0 := by
    rcases s.property with e|e
    · apply mul_eq_zero_of_right
      have hsz := congrArg ((D.M:ℝ) * ·) (R.size s 1)
      rw [← e,ite_eq_right one_ne_zero,B.amount,← e,sub_zero,show -(1:Dir) = 3 by decide] at hsz
      split at hsz
      · exact periodic hsz h₃
      · exact periodic hsz h₁
    · apply mul_eq_zero_of_left
      have hsz := congrArg ((D.M:ℝ) * ·) (R.size s 0)
      rw [← e,ite_eq_right zero_ne_one,B.amount,← e,zero_sub,neg_neg,
        show -(1:Dir) = 3 by decide] at hsz
      split at hsz
      · exact periodic hsz h₁
      · exact periodic hsz h₃
  have he := R.sum_pair (i := 0) (j := 1) (by decide) F F
  rw [Finset.sum_eq_zero (fun s _ => hz s)] at he
  have hf := (mul_self_eq_zero.mp he.symm)
  simp only [F,mul_one,mul_zero,zero_div,Int.fract_zero,sub_zero] at hf
  obtain ⟨z,hz'⟩ := Int.fract_eq_zero_iff.mp hf
  have hd : (4:ℤ) ∣ D.M := by
    refine ⟨z,?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  have hm := D.M_mod h
  omega

theorem odd_adj (h : ¬ 8 ∣ k) (hl : D.L % 4 = 2) :
    (B.total 1 % 4 = 3 ∧ B.total 3 % 4 = 1) ∨ (B.total 1 % 4 = 1 ∧ B.total 3 % 4 = 3) := by
  obtain ⟨a,b,hb,e⟩ := B.parity_rule h
  have hsum := B.adj
  have hn := B.not_both h
  have ha : ¬ B.total 1 % 4 = 2 := by
    intro he
    have hd : (4:ℤ) ∣ (B.total 1:ℤ)-D.L := by omega
    have hf : (4:ℤ) ∣ (D.L:ℤ) * b := e ▸ dvd_mul_of_dvd_left hd a
    have hh := Int.emod_eq_zero_of_dvd hf
    rw [Int.mul_emod,show (D.L:ℤ)%4 = 2 by omega] at hh
    rw [Int.odd_iff] at hb
    omega
  omega

theorem even_adj (h : ¬ 8 ∣ k) (hl : Odd D.L) :
    Even (B.total 1) ∧ Even (B.total 3) := by
  obtain ⟨a,b,hb,e⟩ := B.parity_rule h
  have hh : Odd ((B.total 1:ℤ) - D.L) := by
    apply (Int.odd_mul.mp (show Odd (((B.total 1:ℤ)-D.L)*a) from ?_)).1
    rw [e]
    exact Odd.mul (Int.odd_iff.mpr (by rw [Nat.odd_iff] at hl; omega)) hb
  have hsum := B.adj
  rw [Int.odd_iff] at hh
  rw [Nat.odd_iff] at hl
  rw [Nat.even_iff,Nat.even_iff]
  omega

def oddData (h : ¬ 8 ∣ k) (hh : Odd D.H) (hl : D.L % 4 = 2) : OddData D where
  a := B.a
  apos := B.apos
  lengths := B.lengths
  vertices := D.vertices B.red
  hw := D.width_eq
  hwOdd := hh
  side := D.M_mod h
  nonzero := R.offset_ne
  across := by change B.total 2 % 4 = 2; rwa [B.perp]
  around := B.odd_adj h hl
  counts := D.even_pop h

end Poly.HexStrip.Rows.Lattice
