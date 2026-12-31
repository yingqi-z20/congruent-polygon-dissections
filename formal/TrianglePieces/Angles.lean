module

public import Poly.AreaTriangle
public import Poly.Center
public import Poly.HalfOddTriangle
public import Poly.WindingConvex

@[expose] public section

/-! Angle accounting for arbitrary nondegenerate triangles. All turns are
measured in radians. Orientation is used only in the proof of the sum. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta TriGrid HalfOdd
open scoped Real ComplexConjugate Classical

variable {a b c x y z : ℂ}

def ang (a b c : ℂ) : ℝ := |arg ((c-a)/(b-a))|

theorem ang_swap (a b c : ℂ) : ang a c b = ang a b c := by
  rw [ang,ang,← inv_div,abs_arg_inv]

theorem ang_iso (f : Iso) (a b c : ℂ) : ang (f a) (f b) (f c) = ang a b c := by
  obtain ⟨w,s,h⟩ := iso_form f
  rw [ang,h c,h a,h b,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ (Circle.coe_ne_zero w)]
  cases s
  · rfl
  · simp only [↓reduceIte,← map_sub,← map_div₀,arg_conj,ang]
    split <;> simp_all only [abs_neg]

theorem ang_ccw (h : 0 < ccw a b c) :
    ang a b c = arg ((c-a)/(b-a)) ∧ 0 < ang a b c ∧ ang a b c < π := by
  have ht := ccw_height h
  rw [← sub_pos,← map_sub] at ht
  change 0 < ((c-a)/(b-a)).im at ht
  have ha := (arg_nonneg_iff.mpr ht.le).lt_of_ne
    (fun he => ht.ne (arg_eq_zero_iff.mp he.symm).2.symm)
  unfold ang
  rw [abs_of_pos ha]
  exact ⟨rfl,ha,arg_lt_pi_iff.mpr (.inr ht.ne')⟩

theorem ccw_flip (a b c : ℂ) : ccw a c b = -ccw a b c := by
  unfold ccw
  ring

theorem ccw_or (h : (interior (tri a b c)).Nonempty) :
    0 < ccw a b c ∨ 0 < ccw a c b := by
  have hd := (Area.tri_nonparallel h).2
  change ((c-a)/(b-a)).im ≠ 0 at hd
  rw [div_im,← sub_div] at hd
  have hh : ccw a b c ≠ 0 := by
    intro e
    apply hd
    rw [show (c-a).im * (b-a).re - (c-a).re * (b-a).im = ccw a b c by unfold ccw; ring,
      e,zero_div]
  rw [ccw_flip a b c]
  exact (lt_or_gt_of_ne hh).elim (fun h' => .inr (neg_pos.mpr h')) .inl

theorem ang_bounds (h : (interior (tri a b c)).Nonempty) :
    0 < ang a b c ∧ ang a b c < π := by
  rcases ccw_or h with h|h
  · exact (ang_ccw h).2
  rw [ang_swap]
  exact (ang_ccw h).2

theorem ccw_ne_all (h : 0 < ccw a b c) : b ≠ a ∧ c ≠ b ∧ a ≠ c :=
  ⟨sub_ne_zero.mp (ccw_ne h),
   sub_ne_zero.mp (ccw_ne (by rwa [ccw_rot] : 0 < ccw b c a)),
   sub_ne_zero.mp (ccw_ne (by rwa [ccw_rot,ccw_rot] : 0 < ccw c a b))⟩

theorem ang_phase (h : 0 < ccw a b c) :
    (ang a b c : Real.Angle) = (arg (a-c) : Real.Angle) + π - arg (b-a) := by
  obtain ⟨ha,_,hc⟩ := ccw_ne_all h
  rw [(ang_ccw h).1,arg_div_coe_angle (sub_ne_zero.mpr hc.symm) (sub_ne_zero.mpr ha),
      ← arg_neg_coe_angle (sub_ne_zero.mpr hc),neg_sub]

theorem angle_sum_ccw (h : 0 < ccw a b c) :
    ang a b c + ang b c a + ang c a b = π := by
  have h' : 0 < ccw b c a := by rwa [ccw_rot]
  have h'' : 0 < ccw c a b := by rwa [ccw_rot]
  have hh : ((ang a b c + ang b c a + ang c a b - π : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_add,Real.Angle.coe_add,ang_phase h,ang_phase h',
      ang_phase h'']
    convert Real.Angle.coe_two_pi using 1
    rw [two_mul,Real.Angle.coe_add]
    abel
  obtain ⟨j,hj⟩ := Real.Angle.coe_eq_zero_iff.mp hh
  rw [zsmul_eq_mul] at hj
  obtain ⟨_,h₁,h₂⟩ := ang_ccw h
  obtain ⟨_,h₃,h₄⟩ := ang_ccw h'
  obtain ⟨_,h₅,h₆⟩ := ang_ccw h''
  rcases lt_trichotomy j 0 with hj'|hj'|hj'
  · have hn : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hn Real.pi_pos.le]
  · rw [hj',Int.cast_zero,zero_mul] at hj
    linarith
  · have hn : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right hn Real.pi_pos.le]

theorem angle_sum (h : (interior (tri a b c)).Nonempty) :
    ang a b c + ang b c a + ang c a b = π := by
  rcases ccw_or h with h|h
  · exact angle_sum_ccw h
  rw [ang_swap,ang_swap b,ang_swap c,add_right_comm]
  exact angle_sum_ccw h

/-- One closed, nondegenerate triangle. Its order and orientation are arbitrary. -/
structure Tri where
  a : ℂ
  b : ℂ
  c : ℂ
  thick : (interior (tri a b c)).Nonempty

namespace Tri
variable (T : Tri)

def body := tri T.a T.b T.c
def pts : Finset ℂ := {T.a,T.b,T.c}

theorem ne : T.a ≠ T.b ∧ T.b ≠ T.c ∧ T.c ≠ T.a := by
  rcases ccw_or T.thick with h|h <;> have := ccw_ne_all h <;> grind

theorem cell : Cell T.body := triangle_cell T.thick

theorem hull : convexHull ℝ (T.pts : Set ℂ) = T.body := by simp [pts,body,tri]

theorem mem {z : ℂ} (h : z ∈ T.pts) : z ∈ T.body :=
  T.hull ▸ (subset_convexHull ℝ (T.pts : Set ℂ) h : z ∈ convexHull ℝ (T.pts : Set ℂ))

theorem card : T.pts.card = 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := T.ne
  simp [pts,h₁,h₂,h₃.symm]

def rot : Tri := ⟨T.b,T.c,T.a,by rw [tri_cycle]; exact T.thick⟩

def move (f : Iso) : Tri :=
  ⟨f T.a,f T.b,f T.c,by
    have he : tri (f T.a) (f T.b) (f T.c) = f '' T.body := by
      simp [body,tri,iso_hull,image_insert_eq]
    rw [he,← iso_int]
    exact T.thick.image _⟩

theorem move_body (f : Iso) : (T.move f).body = f '' T.body := by
  simp [move,body,tri,iso_hull,image_insert_eq]

theorem move_pts (f : Iso) : (T.move f).pts = T.pts.image f := by simp [move,pts]

def mass (z : ℂ) : ℝ :=
  (if z = T.a then ang T.a T.b T.c else 0) +
  (if z = T.b then ang T.b T.c T.a else 0) +
  (if z = T.c then ang T.c T.a T.b else 0)

theorem move_mass (f : Iso) (z : ℂ) : (T.move f).mass (f z) = T.mass z := by
  simp only [mass,move,ang_iso,f.injective.eq_iff]

theorem mass_sum (s : Finset ℂ) (h : T.pts ⊆ s) : ∑ z ∈ s, T.mass z = π := by
  have hs : T.a ∈ s ∧ T.b ∈ s ∧ T.c ∈ s :=
    ⟨h (by simp [pts]),h (by simp [pts]),h (by simp [pts])⟩
  simp only [mass,Finset.sum_add_distrib,Finset.sum_ite_eq',hs.1,hs.2.1,hs.2.2,
    ↓reduceIte,angle_sum T.thick]

theorem mass_nn (z : ℂ) : 0 ≤ T.mass z := by
  simp only [mass,ang]
  split_ifs <;> positivity

theorem mass_zero (h : z ∉ T.pts) : T.mass z = 0 := by
  simp only [pts,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  simp [mass,h.1,h.2.1,h.2.2]

theorem mass_bounds (h : z ∈ T.pts) : 0 < T.mass z ∧ T.mass z < π := by
  obtain ⟨ha,hb,hc⟩ := T.ne
  simp only [pts,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · simpa [mass,ha,hc.symm] using ang_bounds T.thick
  · simpa [mass,rot,ha.symm,hb] using ang_bounds T.rot.thick
  · simpa [mass,rot,hb.symm,hc] using ang_bounds T.rot.rot.thick

end Tri
end Poly.Pieces
