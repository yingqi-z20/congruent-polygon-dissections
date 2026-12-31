module

public import Poly.HexStripArithmetic
public import Poly.HexStripEquations
public import Poly.HexStripImage
public import Poly.HexPlaneStripMotion
public import Poly.HexPlaneStripOdd
public import Poly.HexPlaneStripPositive

@[expose] public section

/-! The two theorems of `hexagon/strips.zh.md` from actual dissections.
Only the hypothesis that the single prototile is a swept strip is needed.
The width and the length in the identities below are its Euclidean lengths. -/

noncomputable section
namespace Poly
open Set Hepta
namespace HexStrip

variable {n k : ℕ}

namespace Strip

variable {P : Set ℂ}

def totalLength (S : Strip P) : ℝ := ∑ l : Fin S.m, ‖S.p (l.val+1) - S.p l.val‖

theorem totalLength_pos (S : Strip P) : 0 < S.totalLength := by
  have h (l : Fin S.m) : 0 < ‖S.p (l.val+1) - S.p l.val‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact S.nonparallel l (by rw [he,map_zero])
  exact Finset.sum_pos (fun i _ => h i) ⟨⟨0,S.pos⟩,Finset.mem_univ _⟩

/-- Refine each congruent copy along its path. Reflections are allowed. -/
def paving (D : Dissection n k) (S : Strip D.P) : Paving n (Fin k × Fin S.m) where
  p t := (S.image (D.f t.1)).p t.2.val
  u t := (S.image (D.f t.1)).w
  v t := (S.image (D.f t.1)).p (t.2.val+1) - (S.image (D.f t.1)).p t.2.val
  hu t := (S.image (D.f t.1)).wn
  hv t := (S.image (D.f t.1)).nonparallel t.2
  tiling := D.tiling.bind (B := fun s (l : Fin S.m) =>
    para ((S.image (D.f s)).p l.val) (S.image (D.f s)).w
      ((S.image (D.f s)).p (l.val+1) - (S.image (D.f s)).p l.val))
    (fun s => (S.image (D.f s)).tiling)

/-- Integrality of the width ratio and both length identities for the
given strip itself. The regular polygon has circumradius one. -/
theorem identities (D : Dissection (2*n) k) (S : Strip D.P) (hn : 3 ≤ n) :
    ∃ q N M : ℕ, 0 < q ∧ 0 < N ∧ sideLength n = q*‖S.w‖ ∧
      (k:ℝ)*‖S.w‖*S.totalLength = (n.choose 2:ℝ)*(sideLength n)^2 ∧
      (N:ℝ)*S.totalLength + (M:ℝ)*‖S.w‖ = ((n:ℝ)-1)*sideLength n := by
  let T := S.paving D
  let A := T.axes hn
  let w := ‖S.w‖ / sideLength n
  let L := fun l : Fin S.m => ‖S.p (l.val+1) - S.p l.val‖ / sideLength n
  have hs := sideLength_pos hn
  have hw : 0 < w := div_pos (norm_pos_iff.mpr S.wn) hs
  have he : ∑ l, L l = S.totalLength / sideLength n := by
    rw [totalLength,Finset.sum_div]
  have hL : 0 < ∑ l, L l := he.symm ▸ div_pos S.totalLength_pos hs
  have ha (t) : |A.a t| = w := by
    rw [A.abs_a hn]
    exact congrArg (· / sideLength n) (S.image_width (D.f t.1))
  have hb (t) : |A.b t| = L t.2 := by
    rw [A.abs_b hn]
    exact congrArg (· / sideLength n) (S.image_length (D.f t.1) t.2.val)
  obtain ⟨s,_⟩ := D.covered (sec_origin_mem (by omega))
  have hk : 0 < k := Nat.zero_lt_of_lt s.isLt
  obtain ⟨q,hq,eq⟩ := A.integral hn hw ha
  have area := A.area_equation hn ha hb
  obtain ⟨N,M,hN,slice⟩ := A.slice_equation hn hk S.pos (fun _ _ _ => rfl)
    (fun _ _ _ => (add_sub_cancel _ _).symm) hw hL ha hb
  rw [he] at area slice
  unfold w at eq area slice
  refine ⟨q,N,M,hq,hN,?_,?_,?_⟩
  · rw [← mul_div_assoc,eq_div_iff hs.ne',one_mul] at eq
    exact eq
  · rw [← mul_div_assoc (k:ℝ),div_mul_div_comm,div_eq_iff (mul_ne_zero hs.ne' hs.ne'),← pow_two] at area
    exact area
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff hs.ne'] at slice
    exact slice

end Strip

namespace StripDissection

theorem pos (h : StripDissection n k) (hn : 3 ≤ n) : 0 < k := by
  obtain ⟨D,_⟩ := h
  obtain ⟨s,_⟩ := D.covered (sec_origin_mem hn)
  exact Nat.zero_lt_of_lt s.isLt

theorem not_odd (h : StripDissection n k) (hn : 3 ≤ n) : ¬ Odd n := by
  obtain ⟨D,⟨S⟩⟩ := h
  exact (S.paving D).not_odd hn

theorem lengths (h : StripDissection (2*n) k) (hn : 3 ≤ n) : HexStrip.lengths n k := by
  obtain ⟨D,⟨S⟩⟩ := h
  obtain ⟨q,N,M,hq,hN,eq,area,slice⟩ := S.identities D hn
  exact ⟨sideLength n,‖S.w‖,S.totalLength,q,N,M,sideLength_pos hn,norm_pos_iff.mpr S.wn,
    S.totalLength_pos,hq,hN,eq,area,slice⟩

/-- For n = 2 the arithmetic condition is automatic. -/
theorem feasible (h : StripDissection (2*n) k) (hn : 2 ≤ n) : HexStrip.feasible n k := by
  rcases hn.eq_or_lt with he|hl
  · subst n
    exact ⟨k,1,0,h.pos (by decide),by decide,by simp [pow_two]⟩
  exact (h.lengths hl).feasible hn

/-- Theorem 2 of `hexagon/strips.zh.md`. -/
theorem bound (h : StripDissection (2*n) k) (hn : 2 ≤ n) :
    n ≤ 2 * Nat.gcd k (n.choose 2) * squarePart (k / Nat.gcd k (n.choose 2)) :=
  (h.feasible hn).bound hn (h.pos (by omega))

theorem squarefree_bound (h : StripDissection (2*n) k) (hn : 2 ≤ n) (hs : Squarefree k) :
    n ≤ 2 * Nat.gcd k (n.choose 2) :=
  (h.feasible hn).squarefree_bound hn (h.pos (by omega)) hs

theorem prime_dvd (h : StripDissection (2*n) k) (hp : Nat.Prime n)
    (hn : 2 < n) (hs : Squarefree k) : n ∣ k :=
  (h.feasible hp.two_le).prime_dvd hp hn (h.pos (by omega)) hs

end StripDissection
end HexStrip

open HexStrip

/-- Theorem 1 of `hexagon/strips.zh.md`. -/
theorem hexagon_strip_iff {k : ℕ} (hk : 0 < k) :
    StripDissection 6 k ↔ 3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s^2 ∣ k := by
  refine ⟨fun h => ?_,hexagon_strip_sufficient hk⟩
  exact (StripDissection.lengths (n := 3) h le_rfl).hexagon hk

end Poly
