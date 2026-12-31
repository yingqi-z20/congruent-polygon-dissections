module

public import Poly.HexPlaneTournament
public import Poly.HexPlaneStripMotion

@[expose] public section

/-!
# Groups of congruent parallelograms

The generating vectors are arbitrary nonparallel vectors. Only the
prototype needs to carry the auxiliary tiling. The isometries of the
original dissection transport this entire tiling to the other copies.
-/

noncomputable section
namespace Poly
open Set Hepta HexStrip HexArrows

structure Parallelograms (P : Set ℂ) (r : ℕ) where
  c : ℂ
  u : ℂ
  v : ℂ
  hu : u ≠ 0
  hv : height u v ≠ 0
  f : Fin r → Iso
  tiling : Tiling P (fun l => f l '' para c u v)

/-- The parts and the unions of their interiors need not be connected. -/
def ParaDissection (k r : ℕ) : Prop := ∃ D : Dissection 6 k, Nonempty (Parallelograms D.P r)

namespace Parallelograms
variable {k r : ℕ} (D : Dissection 6 k) (S : Parallelograms D.P r)

def paving : Paving (2*3) (Faces k r) where
  p t := D.f t.1 (S.f t.2 S.c)
  u t := (D.f t.1).toRealLinearIsometryEquiv ((S.f t.2).toRealLinearIsometryEquiv S.u)
  v t := (D.f t.1).toRealLinearIsometryEquiv ((S.f t.2).toRealLinearIsometryEquiv S.v)
  hu t := mt (D.f t.1).toRealLinearIsometryEquiv.map_eq_zero_iff.mp
    (mt (S.f t.2).toRealLinearIsometryEquiv.map_eq_zero_iff.mp S.hu)
  hv t := iso_height_ne _
    (mt (S.f t.2).toRealLinearIsometryEquiv.map_eq_zero_iff.mp S.hu)
    (iso_height_ne _ S.hu S.hv)
  tiling := by
    have h := D.tiling.bind (B := fun i j => D.f i '' (S.f j '' para S.c S.u S.v))
      (fun i => S.tiling.image _)
    simp only [iso_para] at h
    exact h

theorem copies : Copies (S.paving D) := by
  constructor
  intro a b
  let g := (D.f a).toRealLinearIsometryEquiv.symm.trans (D.f b).toRealLinearIsometryEquiv
  refine ⟨g,?_,?_,?_⟩
  · intro l
    simp [g,paving]
  · intro l
    simp [g,paving]
  · intro l m
    simp only [paving,g,LinearIsometryEquiv.trans_apply,← iso_sub,
      LinearIsometryEquiv.symm_apply_apply]

/-- Both reciprocal side lengths are integers. Coprime denominators
would force the piece count to divide two or be divisible by three. -/
theorem lengths :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ sideLength 3 = p*‖S.u‖ ∧ sideLength 3 = q*‖S.v‖ ∧
      k*r = 3*(p*q) ∧ (Nat.Coprime p q → ¬ 3 ∣ k → k ∣ 2) := by
  let T := S.paving D
  let A := T.axes (n := 3) le_rfl
  let x := ‖S.u‖ / sideLength 3
  let y := ‖S.v‖ / sideLength 3
  have hs := sideLength_pos le_rfl
  have vn : S.v ≠ 0 := fun h => S.hv (by rw [h,map_zero])
  have hx : 0 < x := div_pos (norm_pos_iff.mpr S.hu) hs
  have hy : 0 < y := div_pos (norm_pos_iff.mpr vn) hs
  have ha (t) : |A.a t| = x := by
    rw [A.abs_a le_rfl]
    simp only [x,T,paving,LinearIsometryEquiv.norm_map]
  have hb (t) : |A.b t| = y := by
    rw [A.abs_b le_rfl]
    simp only [y,T,paving,LinearIsometryEquiv.norm_map]
  obtain ⟨p,hp,ep⟩ := A.integral le_rfl hx ha
  obtain ⟨q,hq,eq⟩ := (reversedAxes A).integral le_rfl hy hb
  have et : k*r = 3*(p*q) := by
    have h := A.area le_rfl
    simp only [ha,hb,Finset.sum_const,Finset.card_univ,Faces,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,show Nat.choose 3 2 = 3 by decide] at h
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul (3:ℕ),Nat.cast_mul p]
    apply mul_right_cancel₀ (mul_ne_zero hx.ne' hy.ne')
    rw [h,mul_assoc (↑(3:ℕ):ℝ),mul_mul_mul_comm (p:ℝ),← ep,← eq,mul_one,mul_one]
  refine ⟨p,q,hp,hq,?_,?_,et,fun cop => (S.copies D).dvd_two
    (A := A) (p := p) (q := q) ⟨hp,hq,cop,fun t => by rw [ha,← ep],fun t => by rw [hb,← eq]⟩⟩
  · unfold x at ep
    rwa [← mul_div_assoc,eq_div_iff hs.ne',one_mul] at ep
  · unfold y at eq
    rwa [← mul_div_assoc,eq_div_iff hs.ne',one_mul] at eq

end Parallelograms
end Poly
