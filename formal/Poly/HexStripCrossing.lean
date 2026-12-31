module

public import Poly.HexStripHalf

@[expose] public section

/-! A crossing of a neighboring strip contributes exactly the
change of one halved coordinate times the parity of the other.
A perpendicular crossing contributes zero. -/
noncomputable section
namespace Poly.HexStrip.Rows

@[simp] theorem move_ne {x : Vec} {i j : Dir} {a : ℤ} (h : i ≠ j) :
    move x j a i = x i := by rw [move,ite_eq_right h,add_zero]

theorem exact_mod {a b n : ℤ} (h : a = b) : a ≡ b [ZMOD n] := by rw [h]

private theorem half_weight_cross {i j : Dir} (h : adj i j) (x : Vec) {a : ℤ} (ha : a % 4 = 2) :
    halfWeight i (move x j a) - halfWeight i x ≡ x (i+2) * (x i/2) [ZMOD 2] := by
  have hne := (show ∀ i j : Dir, adj i j → i+2 ≠ j by decide) i j h
  rw [halfWeight,halfWeight,move_ne hne,move_ne (adj_ne h),← mul_sub,
    add_sub_add_left_eq_sub,← mul_sub,half_cross h]
  have e : Odd ((x j+a)/2-x j/2) := Int.odd_iff.mpr (by omega)
  rw [mul_comm (x i/2)]
  refine ((odd_mod e _).mul_left _).trans ?_
  exact (show x (i+2)%2 ≡ x (i+2) [ZMOD 2] from Int.emod_emod ..).mul_right _

private theorem half_weight_perp {i j : Dir} (h : i = j+2) (x : Vec) {a : ℤ}
    (ha : a % 4 = 2) (hx : Even (x j)) :
    halfWeight i (move x j a) - halfWeight i x = 0 := by
  have he : i+2 = j := by rw [h]; exact (show ∀ i : Dir, i+2+2 = i by decide) j
  rw [Int.even_iff] at hx
  rw [halfWeight,halfWeight,he,move,ite_eq_left rfl,show (x j+a)%2 = 0 by omega,
    hx,zero_mul,zero_mul,sub_zero]

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

def η (e : ℤ) : ℤ := if e = -1 then 1 else 0

def changeAt (t : ℕ) (f : ℕ → ℤ) := f (t+1) - f t

namespace EvenData
variable (E : EvenData D)

include E in
theorem sweep_mod (s : Fin k) : (R.orient s * D.H) % 4 = 2 := by
  have h := E.hH
  rcases R.orient_cases s with e|e <;> rw [e] <;> omega

include E in
theorem perp_cross (s : Fin k) (l : Fin m) (h : R.offset l = 2) :
    D.diff s l (halfWeight (R.A.V (s,l))) = 0 := by
  have he := (R.perp_iff s l).mpr h
  rw [PerpData.diff,rectangle,D.top_eq,D.top_eq,half_weight_perp he _ (E.sweep_mod s)
    (E.even_axis s l.val),half_weight_perp he _ (E.sweep_mod s) (E.even_axis s (l.val+1)),sub_zero]

include E in
theorem adj_cross (s : Fin k) (l : Fin m) (h : R.offset l ≠ 2) :
    D.diff s l (halfWeight (R.A.V (s,l))) ≡
      D.pos s l.val (R.A.V (s,l)+2) *
        changeAt l.val (fun t => D.pos s t (R.A.V (s,l)) / 2) [ZMOD 2] := by
  have hi := adj_symm ((R.leg_case s l).resolve_right (mt (R.perp_iff s l).mp h))
  rw [PerpData.diff,rectangle,D.top_eq,D.top_eq]
  refine ((half_weight_cross hi _ (E.sweep_mod s)).sub
    (half_weight_cross hi _ (E.sweep_mod s))).trans ?_
  have ht : D.pos s (l.val+1) (R.A.V (s,l)+2) = D.pos s l.val (R.A.V (s,l)+2) := by
    rw [E.toLattice.pos_next,move_ne ((show ∀ i : Dir, i+2 ≠ i by decide) _)]
  rw [ht,← mul_sub,changeAt]
  apply Int.ModEq.mul_left
  unfold Int.ModEq
  omega

private theorem pos_mod (s : Fin k) {c : Dir} (hc : c = 1 ∨ c = 3) (t : ℕ) (ht : t ≤ m) :
    D.pos s t (R.axisOf s c) ≡ E.toLattice.distance c t [ZMOD 2] := by
  have he := Int.even_iff.mp (E.even_ends s (R.axisOf_adj s hc)).1
  rw [E.toLattice.pos s t ht]
  rcases R.walkSign_cases s c with h|h <;> rw [h] <;> unfold Int.ModEq <;> omega

def portion (c : Dir) (t : ℕ) := E.toLattice.distance c t / 2

private theorem delta_mod (s : Fin k) {c : Dir} (hc : c = 1 ∨ c = 3) (l : Fin m) :
    changeAt l.val (fun t => D.pos s t (R.axisOf s c) / 2) ≡
      changeAt l.val (E.portion c) +
        η (R.walkSign s c) * changeAt l.val (E.toLattice.distance c) [ZMOD 2] := by
  have hz := (E.even_ends s (R.axisOf_adj s hc)).1
  have ht (t : ℕ) (h : t ≤ m) : D.pos s t (R.axisOf s c) / 2 ≡
      D.pos s 0 (R.axisOf s c) / 2 + E.portion c t +
        η (R.walkSign s c) * E.toLattice.distance c t [ZMOD 2] := by
    rw [E.toLattice.pos s t h]
    exact half_move hz (R.walkSign_cases s c)
  rw [changeAt,changeAt,changeAt,mul_sub]
  refine ((ht _ l.isLt).sub (ht _ l.isLt.le)).trans ?_
  apply exact_mod
  abel

private theorem cross_mod (s : Fin k) (l : Fin m) {c d : Dir}
    (hc : R.offset l = c) (hd : (c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1)) :
    D.diff s l (halfWeight (R.A.V (s,l))) ≡
      E.toLattice.distance d l.val *
        (changeAt l.val (E.portion c) +
          η (R.walkSign s c) * changeAt l.val (E.toLattice.distance c)) [ZMOD 2] := by
  have ha : c = 1 ∨ c = 3 := hd.imp And.left And.left
  have hb : d = 1 ∨ d = 3 := hd.symm.imp And.right And.right
  have he : R.axisOf s c + 2 = R.axisOf s d := by
    have h (i : Dir) : i+1+2 = i-1 ∧ i-1+2 = i+1 :=
      (show ∀ i : Dir, i+1+2 = i-1 ∧ i-1+2 = i+1 by decide) i
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases R.axisOf_pair s with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;>
      first | exact (h _).1 | exact (h _).2
  have hn : R.offset l ≠ 2 := by rw [hc]; rcases ha with rfl|rfl <;> decide
  refine (E.adj_cross s l hn).trans ?_
  rw [← R.axisOf_leg,hc,he]
  exact (E.pos_mod s hb _ l.isLt.le).mul (E.delta_mod s ha l)

def part (c d : Dir) (t : ℕ) :=
  E.toLattice.distance d t * changeAt t (E.portion c)

def gap (c d : Dir) (t : ℕ) :=
  E.toLattice.distance d t * changeAt t (E.toLattice.distance c)

private theorem vanish_term {c : Dir} (l : Fin m) (hl : R.offset l ≠ c) (d : Dir) :
    E.part c d l.val = 0 ∧ E.gap c d l.val = 0 := by
  simp only [part,gap,changeAt,portion,E.toLattice.dist_next c l,ite_eq_right hl,add_zero,
    sub_self,mul_zero,and_self]

theorem transverse (s : Fin k) (l : Fin m) :
    D.diff s l (halfWeight (R.A.V (s,l))) ≡
      E.part 1 3 l.val + E.part 3 1 l.val +
        η (R.walkSign s 1) * E.gap 1 3 l.val + η (R.walkSign s 3) * E.gap 3 1 l.val [ZMOD 2] := by
  have h0 := R.offset_ne l
  rcases (show ∀ i : Dir, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 by decide) _ h0 with h|h|h
  · obtain ⟨u,v⟩ := E.vanish_term (c := 3) l (by rw [h]; decide) 1
    rw [u,v]
    refine (E.cross_mod s l h (d := 3) (Or.inl ⟨rfl,rfl⟩)).trans ?_
    unfold part gap
    apply exact_mod
    ring
  · obtain ⟨u,v⟩ := E.vanish_term (c := 3) l (by rw [h]; decide) 1
    obtain ⟨a,b⟩ := E.vanish_term (c := 1) l (by rw [h]; decide) 3
    simp only [u,v,a,b,E.perp_cross s l h,mul_zero,add_zero,Int.ModEq.refl]
  · obtain ⟨u,v⟩ := E.vanish_term (c := 1) l (by rw [h]; decide) 3
    rw [u,v]
    refine (E.cross_mod s l h (d := 1) (Or.inr ⟨rfl,rfl⟩)).trans ?_
    unfold part gap
    apply exact_mod
    ring

end EvenData
end Poly.HexStrip.Rows
