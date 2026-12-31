module

public import Poly.HexStripTheorem
public import Poly.HexStripPositive

@[expose] public section

/-! Bookkeeping of directions under rotations and reflections.
The complex ratio z/conj(z) records an unoriented line. The relative
axis of a leg is preserved by rotations and negated by reflections. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta Complex
open scoped ComplexConjugate

namespace Directions
variable {n : ℕ} [NeZero n] {u v : ℂ}

private def phase (z : ℂ) : ℂ := z / conj z

private theorem phase_ne (hu : u ≠ 0) : phase u ≠ 0 :=
  div_ne_zero hu (by simpa using hu)

private theorem phase_mul (x y : ℂ) : phase (x*y) = phase x * phase y := by
  rw [phase,map_mul,mul_div_mul_comm,phase,phase]

private theorem phase_real {a : ℝ} (ha : a ≠ 0) (z : ℂ) : phase (a • z) = phase z := by
  rw [real_smul,phase_mul,phase,conj_ofReal,div_self (ofReal_ne_zero.mpr ha),one_mul]

private theorem phase_conj (z : ℂ) : phase (conj z) = (phase z)⁻¹ := by
  rw [phase,phase,starRingEnd_self_apply,inv_div]

private def code (i : Fin n) := root n ^ i.val

private theorem code_injective : Function.Injective (code (n := n)) := by
  intro i j h
  exact Fin.ext ((root_primitive (NeZero.pos n)).pow_inj i.isLt j.isLt h)

private theorem code_sub (i j : Fin n) : code (i-j) = code i / code j := by
  have add (i j : Fin n) : code (i+j) = code i * code j := by
    rw [code,code,code,Fin.val_add,← pow_add]
    simpa only [← (root_primitive (NeZero.pos n)).eq_orderOf] using
      pow_mod_orderOf (root n) (i.val+j.val)
  apply (eq_div_iff (show code j ≠ 0 from pow_ne_zero j.val (sec_root_ne n))).mpr
  rw [← add,sub_add_cancel]

private theorem phase_edge (i : Fin n) :
    phase (edge i) = code i * phase (root (2*n)-1) := by
  have hr : ‖root (2*n)^i.val‖ = 1 :=
    norm_eq_one_of_pow_eq_one (root_pow_n (show 0 < 2*n by have := NeZero.pos n; omega) _) (by
      have := NeZero.pos n; omega)
  rw [edge,dir,phase_mul,phase,← inv_eq_conj hr,div_inv_eq_mul,← pow_two,← pow_mul,
    mul_comm i.val, pow_mul,← Rotating.double_root (NeZero.pos n),code]

theorem axis_motion (n : ℕ) [NeZero n] (hn : 3 ≤ n) (g : Iso) :
    ∃ flip : Bool, ∀ (u v : ℂ) (i j i' j' : Fin n),
      u ≠ 0 → v ≠ 0 → height (edge i) u = 0 → height (edge j) v = 0 →
      height (edge i') (g.toRealLinearIsometryEquiv u) = 0 →
      height (edge j') (g.toRealLinearIsometryEquiv v) = 0 →
      j' - i' = if flip then -(j-i) else j-i := by
  have eq (i j : Fin n) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
      (hi : height (edge i) u = 0) (hj : height (edge j) v = 0) :
      code (j-i) = phase v / phase u := by
    obtain ⟨a,ha,rfl⟩ := parallel_smul (edge_ne hn i) hu hi
    obtain ⟨b,hb,rfl⟩ := parallel_smul (edge_ne hn j) hv hj
    have hd : root (2*n)-1 ≠ 0 :=
      sub_ne_zero.mpr ((root_primitive (by omega : 0 < 2*n)).ne_one (by omega))
    rw [phase_real ha,phase_real hb,phase_edge,phase_edge,mul_div_mul_right _ _ (phase_ne hd),code_sub]
  obtain ⟨x,b,hx⟩ := iso_form g
  refine ⟨b,?_⟩
  intro u v i j i' j' hu hv hi hj hi' hj'
  apply code_injective
  rw [eq _ _ (mt g.toRealLinearIsometryEquiv.map_eq_zero_iff.mp hu)
    (mt g.toRealLinearIsometryEquiv.map_eq_zero_iff.mp hv) hi' hj']
  have he (z) : g.toRealLinearIsometryEquiv z = x * (if b then conj z else z) := by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,hx,add_sub_cancel_left]
  rw [he,he,phase_mul,phase_mul,mul_div_mul_left _ _ (phase_ne (Circle.coe_ne_zero x))]
  cases b
  · exact (eq i j hu hv hi hj).symm
  · simp only [↓reduceIte,neg_sub,phase_conj,inv_div_inv]
    exact (eq j i hv hu hj hi).symm

end Directions

/-- A refined strip dissection, recording both the common trace and the
directions of the individual copies. Lengths are in units of one outer side. -/
structure Rows (n k m : ℕ) [NeZero n] where
  hn : 3 ≤ n
  hk : 0 < k
  hm : 0 < m
  T : Paving (2*n) (Fin k × Fin m)
  A : T.Axes
  w : ℝ
  L : Fin m → ℝ
  axis : Fin k → Fin n
  flip : Fin k → Bool
  offset : Fin m → Fin n
  hu : ∀ s l, A.U (s,l) = axis s
  hv : ∀ s l, A.V (s,l) - axis s = if flip s then -offset l else offset l
  width : ∀ t, |A.a t| = w
  length : ∀ t, |A.b t| = L t.2
  same : ∀ s l r, T.u (s,l) = T.u (s,r)
  link : ∀ s l (hl : l+1 < m), T.p (s,⟨l+1,hl⟩) =
      T.p (s,⟨l,by omega⟩) + T.v (s,⟨l,by omega⟩)

variable {n k m : ℕ} [NeZero n]

/-- Transport a single chosen strip to each copy using the actual motions. -/
def Strip.rows (D : Dissection (2*n) k) (S : Strip D.P) (hn : 3 ≤ n) : Rows n k S.m := by
  let T := S.paving D
  let A := T.axes hn
  let l₀ : Fin S.m := ⟨0,S.pos⟩
  have hk : 0 < k := by
    obtain ⟨s,_⟩ := D.covered (sec_origin_mem (by omega))
    exact Nat.zero_lt_of_lt s.isLt
  let o : Fin k := ⟨0,hk⟩
  let axis (s : Fin k) := A.U (s,l₀)
  let offset (l : Fin S.m) := A.V (o,l) - axis o
  have hu (s l) : A.U (s,l) = axis s :=
    (A.equal_u hn (t := (s,l)) (t' := (s,l₀)) rfl).1
  choose f hf using fun s => Directions.axis_motion n hn (D.rel o s)
  refine ⟨hn,hk,S.pos,T,A,‖S.w‖ / sideLength n,
    fun l => ‖S.p (l.val+1) - S.p l.val‖ / sideLength n,axis,f,offset,hu,?_,?_,?_,
    fun _ _ _ => rfl,fun _ _ _ => (add_sub_cancel _ _).symm⟩
  · intro s l
    have he (x y : ℂ) :
        (D.rel o s).toRealLinearIsometryEquiv (D.f o x - D.f o y) = D.f s x - D.f s y := by
      rw [iso_sub]
      simp [Dissection.rel]
    have e₁ : (D.rel o s).toRealLinearIsometryEquiv (T.u (o,l)) = T.u (s,l) := by
      change (D.rel o s).toRealLinearIsometryEquiv ((D.f o).toRealLinearIsometryEquiv S.w) =
        (D.f s).toRealLinearIsometryEquiv S.w
      rw [IsometryEquiv.toRealLinearIsometryEquiv_apply (D.f o),
        IsometryEquiv.toRealLinearIsometryEquiv_apply (D.f s)]
      exact he S.w 0
    have e₂ : (D.rel o s).toRealLinearIsometryEquiv (T.v (o,l)) = T.v (s,l) :=
      he (S.p (l.val+1)) (S.p l.val)
    apply hf s (T.u (o,l)) (T.v (o,l)) (axis o) (A.V (o,l)) (axis s) (A.V (s,l)) (T.hu _)
    · intro h
      exact T.hv (o,l) (by rw [h,map_zero])
    · rw [A.height_u hn,hu]
    · rw [A.height_v hn]
    · rw [e₁,A.height_u hn,hu]
    · rw [e₂,A.height_v hn]
  · intro t
    rw [A.abs_a hn]
    exact congrArg (· / sideLength n) (S.image_width (D.f t.1))
  · intro t
    rw [A.abs_b hn]
    exact congrArg (· / sideLength n) (S.image_length (D.f t.1) t.2.val)

namespace Rows
variable (R : Rows n k m)

theorem wpos : 0 < R.w := by
  let t : Fin k × Fin m := (⟨0,R.hk⟩,⟨0,R.hm⟩)
  rw [← R.width t]
  exact abs_pos.mpr (R.A.ha t)

theorem lpos (l : Fin m) : 0 < R.L l := by
  rw [← show |R.A.b (⟨0,R.hk⟩,l)| = R.L l from R.length _]
  exact abs_pos.mpr (R.A.hb _)

def span (r : Fin n) : ℝ := ∑ l, if R.offset l = r then R.L l else 0

def amount (s : Fin k) (j : Fin n) : ℝ :=
  ∑ l : Fin m, if R.A.V (s,l) = j then R.L l else 0

theorem amount_eq (s : Fin k) (j : Fin n) :
    R.amount s j = if R.flip s then R.span (-(j-R.axis s)) else R.span (j-R.axis s) := by
  unfold amount span
  split
  · rename_i h
    apply Finset.sum_congr rfl
    intro l _
    have e := R.hv s l
    rw [ite_eq_left h] at e
    have eq : R.A.V (s,l) = j ↔ R.offset l = -(j-R.axis s) := by
      rw [← neg_eq_iff_eq_neg,← e,sub_left_inj]
    simp only [eq]
  · rename_i h
    apply Finset.sum_congr rfl
    intro l _
    have e := R.hv s l
    rw [ite_eq_right h] at e
    simp only [← e,sub_left_inj]

def partArea (i j : Fin n) : ℝ :=
  ∑ s, if R.axis s = i then R.w * R.amount s j else 0

private theorem partArea_eq (i j : Fin n) :
    R.partArea i j = ∑ t, if R.A.U t = i ∧ R.A.V t = j then |R.A.a t| * |R.A.b t| else 0 := by
  rw [Fintype.sum_prod_type,partArea]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : R.axis s = i
  · simp [R.hu,R.width,R.length,h,amount,Finset.mul_sum]
  · simp [R.hu,h]

theorem pair_area {i j : Fin n} (hij : i ≠ j) : R.partArea i j + R.partArea j i = 1 := by
  rw [R.partArea_eq,R.partArea_eq,← Finset.sum_add_distrib]
  have h := R.A.sum_rect R.hn i j id id
  rw [ite_eq_right hij,id_eq,id_eq,sub_zero,one_mul] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro t _
  rw [Paving.Axes.rect,inc_id,inc_id,inc_id,inc_id,mul_comm |R.A.b t|]
  simp only [eq_comm,and_comm]

end Rows
end Poly.HexStrip
