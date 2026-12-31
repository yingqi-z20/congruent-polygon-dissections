module

public import Poly.TriQuot
public import Poly.TriBuffer
public import Poly.TriRow
public import Poly.TriBand
public import Poly.TriChamber
public import Poly.TriDouble
public import Poly.TriGridCompose
public import Poly.Euclidean

@[expose] public section

/-! The equilateral triangle admits every positive multiple of three.
The quotient calculation, its simulation by actual rows, the paired
chessboards, and the isometries of the triangular chambers are all internal. -/

namespace Poly
open TriWords TriBoard

theorem TriWords.make_slope (m : ℕ) :
    ∃ H : ℕ, 0 < H ∧ 2*m+1 ∣ H ∧ Flow m (run 0 H) (desc 0 H) :=
  Stable.realize (TriQuot.empty_slope m (Stable m) Stable.flow Stable.trans
    Stable.append (Stable.add m) (Stable.del m))

theorem triangle_boards (m : ℕ) :
    ∃ N : ℕ, 0 < N ∧ 2*m+1 ∣ N ∧ ∀ e, Tiled m (board N e) := by
  obtain ⟨H,hH,hd,h⟩ := make_slope m
  obtain ⟨b,hb⟩ := h.band_of_flow
  exact boards_of_band hH hd hb

theorem triangle_odd (m : ℕ) : Splits 3 (3*(2*m+1)) := by
  obtain ⟨N,hN,_,h⟩ := triangle_boards m
  exact Tiled.splits hN h

theorem triangle_twice_odd (m : ℕ) : Splits 3 (6*(2*m+1)) := by
  obtain ⟨N,hN,hd,h⟩ := triangle_boards m
  exact Doubled.splits (N := 48*N) (by omega) (fun e => Double.from_tiled hN hd (h e))

/-- Passing to an odd quotient, twice an odd quotient, or a subdivision
into four small copies exhausts all positive quotients. -/
theorem triangle_three_mul {q : ℕ} (hq : 0 < q) : Splits 3 (3*q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases Nat.even_or_odd q with ⟨r,hr⟩ | ⟨r,hr⟩
    · rcases Nat.even_or_odd r with ⟨s,hs⟩ | ⟨s,hs⟩
      · rw [show 3*q = 3*s*2^2 by omega]
        exact triangle_mul_square (by decide) (ih s (by omega) (by omega))
      · rw [show 3*q = 6*(2*s+1) by omega]
        exact triangle_twice_odd s
    · rw [hr]
      exact triangle_odd r

theorem triangle_three_dvd {k : ℕ} (hk : 0 < k) (hd : 3 ∣ k) : Splits 3 k := by
  obtain ⟨q,rfl⟩ := hd
  exact triangle_three_mul (by omega)

theorem triangle_admits {k : ℕ} (hk : 0 < k) (hd : 3 ∣ k) : Admits 3 k :=
  (splits_iff_admits (by decide : 0 < 3)).mp (triangle_three_dvd hk hd)

end Poly
