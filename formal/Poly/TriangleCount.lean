module

public import Poly.Triangle
public import Poly.TriChamberCount

@[expose] public section

/-! Strengthening of the multiple-of-three theorem. All chambers of all
parts are congruent, with a common scale and an exact count per part. -/

namespace Poly
open TriBoard TriChamber

private theorem count_odd (m : ℕ) :
    ∃ N t : ℕ, 0 < N ∧ 3*(2*m+1)*t = 6*N^2 ∧ WithTriangles N (3*(2*m+1)) t := by
  obtain ⟨N,hN,_,h⟩ := triangle_boards m
  refine ⟨N,_,hN,?_,Tiled.triangles hN h⟩
  calc
    _ = 6*((2*m+1)*(N^2/(2*m+1))) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' (Tiled.dvd_square h)]

private theorem count_twice_odd (m : ℕ) :
    ∃ N t : ℕ, 0 < N ∧ 6*(2*m+1)*t = 6*N^2 ∧ WithTriangles N (6*(2*m+1)) t := by
  obtain ⟨N,hN,hd,h⟩ := triangle_boards m
  have hN' : 0 < 48*N := by omega
  have hd' : 2*m+1 ∣ (48*N)^2 := dvd_pow (dvd_mul_of_dvd_right hd 48) (by decide)
  refine ⟨48*N,_,hN',?_,Doubled.triangles hN' (fun e => Double.from_tiled hN hd (h e))⟩
  rw [mul_assoc,Nat.mul_div_cancel' hd']

theorem triangle_chambers {k : ℕ} (hk : 0 < k) (hd : 3 ∣ k) :
    ∃ N t : ℕ, 0 < N ∧ 0 < t ∧ k*t = 6*N^2 ∧ WithTriangles N k t := by
  suffices ∃ N t : ℕ, 0 < N ∧ k*t = 6*N^2 ∧ WithTriangles N k t by
    obtain ⟨N,t,hN,e,h⟩ := this
    exact ⟨N,t,hN,Nat.pos_of_mul_pos_left (e.symm ▸ (by positivity : 0 < 6*N^2) :
      0 < k*t),e,h⟩
  obtain ⟨q,rfl⟩ := hd
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases Nat.even_or_odd q with ⟨r,hr⟩ | ⟨r,hr⟩
    · rcases Nat.even_or_odd r with ⟨s,hs⟩ | ⟨s,hs⟩
      · obtain ⟨N,t,hN,e,h⟩ := ih s (by omega) (by omega)
        rw [show 3*q = 3*s*2^2 by omega]
        refine ⟨N*2,t,by omega,?_,h.mul_square (by decide)⟩
        rw [mul_right_comm, e]
        ring
      · rw [show 3*q = 6*(2*s+1) by omega]
        exact count_twice_odd s
    · rw [hr]
      exact count_odd r

end Poly
