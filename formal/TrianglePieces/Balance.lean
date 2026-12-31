module

public import TrianglePieces.Angles

@[expose] public section

/-! At every point, interior angles are additive modulo π. This also
works at a T-junction. Twice the angle is the endpoint functional
tested against the arguments of the two unit tangents to each line. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta TriGrid HalfOdd Function
open scoped Real Classical

variable {a b c z : ℂ}

def twice : ℝ →+ Real.Angle := Real.Angle.coeHom + Real.Angle.coeHom

theorem twice_apply (x : ℝ) : twice x = (x : Real.Angle) + (x : Real.Angle) := rfl

theorem twice_pi : twice π = 0 := by
  rw [twice_apply,← Real.Angle.coe_add,← two_mul,Real.Angle.coe_two_pi]

/-- Two distinct representatives of the same angle class differ by at least π. -/
theorem jump_ge {x y : ℝ} (he : twice x = twice y) (hl : y < x) : y+π ≤ x := by
  have hh : twice (x-y) = 0 := by rw [map_sub,he,sub_self]
  rw [twice_apply,← Real.Angle.coe_add,Real.Angle.coe_eq_zero_iff] at hh
  obtain ⟨j,hj⟩ := hh
  rw [zsmul_eq_mul] at hj
  have hp : 0 < (j:ℝ) := pos_of_mul_pos_left (hj.symm ▸ (by linarith : 0 < x-y+(x-y)))
    (by positivity)
  have hu : (1:ℝ) ≤ j := by
    have : (0:ℤ) < j := by exact_mod_cast hp
    exact_mod_cast (show (1:ℤ) ≤ j by omega)
  linarith [mul_le_mul_of_nonneg_right hu Real.pi_pos.le]

def signal (P : Set ℂ) (z : ℂ) : Real.Angle :=
  ∑ᶠ d : Circle, tip P z d • (arg d : Real.Angle)

theorem signal_add {ι : Type*} [Fintype ι] {A : ι → Set ℂ} {P : Set ℂ}
    (ht : Tiling P A) (hp : ∀ i, Region (A i)) (z : ℂ) :
    signal P z = ∑ i, signal (A i) z := by
  unfold signal
  have hf (i) : HasFiniteSupport (fun d : Circle => tip (A i) z d) := by
    simpa only [mul_one] using tip_finite_angle_at (hp i) one_ne_zero z
  rw [← finsum_sum_comm _ (fun d : Circle => fun i => tip (A i) z d • (arg d : Real.Angle))
    (fun i _ => (hf i).smul_left (fun d : Circle => (arg d : Real.Angle)))]
  exact finsum_congr fun d => by
    rw [← Finset.sum_smul,sum_tip A hp ht.apart ht.cover z (Circle.coe_ne_zero d)]

private def delta (z : ℂ) : Weight := fun x _ => if z = x then 1 else 0

private theorem at_delta (P : Set ℂ) (z d : ℂ) :
    atDir (delta z) P d = tip P z d := by
  rw [atDir,finsum_eq_single _ z (by intro x hx; simp [delta,hx.symm])]
  simp [delta]

private def rayTerm (z a b : ℂ) (d : Circle) : Real.Angle :=
  directed (delta z) a b d • (arg d : Real.Angle)

private theorem rayTerm_info (h : b ≠ a) (z : ℂ) :
    HasFiniteSupport (rayTerm z a b) ∧
    (∑ᶠ d, rayTerm z a b d) =
    (if z = b then twice (arg (b-a)) + π else 0) -
    (if z = a then twice (arg (b-a)) + π else 0) := by
  obtain ⟨u,hu,he⟩ := unit_dir (sub_ne_zero.mpr h)
  let d : Circle := ⟨u,by change u ∈ Metric.sphere (0:ℂ) 1; rw [mem_sphere_zero_iff_norm]; exact hu⟩
  have hd : d ≠ -d := by
    intro hh
    have h₀ : (d:ℂ) = -(d:ℂ) := by simpa using congrArg (fun x : Circle => (x:ℂ)) hh
    have h₂ : 2 * (d:ℂ) = 0 := by linear_combination h₀
    exact d.coe_ne_zero ((mul_eq_zero.mp h₂).resolve_left two_ne_zero)
  have hx : height d b = height d a := by rw [he]; exact height_line ..
  have hy : height (-(d:ℂ)) b = height (-(d:ℂ)) a := by simp [hx]
  have hs : support (rayTerm z a b) ⊆ ↑({d,-d} : Finset Circle) := by
    intro e hh
    have hh' : height e b = height e a := by
      by_contra hg
      exact hh (by simp [rayTerm,directed,hg])
    rw [he,map_add,map_smul,smul_eq_mul,add_eq_left] at hh'
    have hm := (mul_eq_zero.mp hh').resolve_left (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    obtain ⟨t,ht⟩ := (height_eq (Circle.coe_ne_zero e)).mp
      (show height e u = height e 0 by rw [map_zero,hm])
    rw [zero_add] at ht
    have ht' : |t| = 1 := by simpa [ht,norm_smul] using hu
    rw [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht' with rfl|rfl
    · exact .inl (Circle.ext (show (e:ℂ) = u by simpa using ht.symm))
    · exact .inr (Circle.ext (show (e:ℂ) = -u by simpa using congrArg Neg.neg ht.symm))
  have ha : arg (b-a) = arg d := by
    have h₁ : b-a = ‖b-a‖ • (d:ℂ) := by nth_rw 1 [he]; rw [add_sub_cancel_left]
    rw [h₁,real_smul,arg_ofReal_mul (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  refine ⟨(Finset.finite_toSet _).subset hs,?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_pair hd]
  simp only [rayTerm,directed,ite_eq_left hx,delta,ha,twice_apply,
    Circle.coe_neg,arg_neg_coe_angle d.coe_ne_zero]
  split_ifs <;> norm_num <;> abel

private theorem signal_ccw (h : 0 < ccw a b c) (ht : (interior (tri a b c)).Nonempty)
    (z : ℂ) : signal (tri a b c) z = twice (Tri.mass ⟨a,b,c,ht⟩ z) := by
  obtain ⟨ha,hb,hc⟩ := ccw_ne_all h
  have ht' : 0 < ccw b c a := by rwa [ccw_rot]
  have ht'' : 0 < ccw c a b := by rwa [ccw_rot]
  have h₁ := rayTerm_info ha z
  have h₂ := rayTerm_info hb z
  have h₃ := rayTerm_info hc z
  have hp (d : Circle) : tip (tri a b c) z d • (arg d : Real.Angle) =
      rayTerm z a b d + rayTerm z b c d + rayTerm z c a d := by
    rw [← at_delta,atDir_triangle _ (triangle_cell ht).body h,add_smul,add_smul]
    rfl
  have hp' : HasFiniteSupport (fun d => rayTerm z a b d + rayTerm z b c d) :=
    h₁.1.add h₂.1
  simp_rw [signal,hp]
  rw [finsum_add_distrib hp' h₃.1,finsum_add_distrib h₁.1 h₂.1,h₁.2,h₂.2,h₃.2]
  have hπ : (π : Real.Angle) + π = 0 := twice_pi
  have eqn {x y u : ℂ} (hh : 0 < ccw x y u) :
      twice (ang x y u) = twice (arg (x-u)) - twice (arg (y-x)) := by
    simp only [twice_apply,ang_phase hh]
    conv_rhs => rw [← add_zero (_ - _),← hπ]
    abel
  simp only [Tri.mass,map_add,apply_ite twice,map_zero,eqn h,eqn ht',eqn ht'']
  split_ifs <;> abel

theorem Tri.signal_mass (T : Tri) (z : ℂ) : signal T.body z = twice (T.mass z) := by
  rcases ccw_or T.thick with h|h
  · exact signal_ccw h T.thick z
  have ht : (interior (tri T.a T.c T.b)).Nonempty := by
    rw [tri,pair_comm T.c]
    exact T.thick
  rw [Tri.body,tri,pair_comm T.b,signal_ccw h ht]
  apply congrArg twice
  simp only [Tri.mass]
  rw [ang_swap T.a T.c T.b,ang_swap T.b T.a T.c,ang_swap T.c T.b T.a,add_right_comm]

theorem signal_triangles {ι : Type*} [Fintype ι] {T : ι → Tri} {P : Set ℂ}
    (ht : Tiling P (fun i => (T i).body)) (z : ℂ) :
    signal P z = twice (∑ i, (T i).mass z) := by
  rw [signal_add ht (fun i => region_cell (T i).cell), map_sum]
  exact Finset.sum_congr rfl fun i _ => (T i).signal_mass z

end Poly.Pieces
