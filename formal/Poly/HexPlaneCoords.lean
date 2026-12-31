module

public import Poly.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Axial coordinates for the regular hexagon

The pair `(x,y)` denotes `x + y exp(πi/3)`. The third coordinate is `-x-y`.
In particular, signed permutations of the three coordinates preserve lengths.
-/

noncomputable section
namespace Poly.HexPlane
open Set Hepta

private theorem sqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

def axial : (ℝ × ℝ) ≃ₗ[ℝ] ℂ where
  toFun p := ⟨p.1 + p.2 / 2, Real.sqrt 3 * p.2 / 2⟩
  invFun z := (z.re - z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3)
  map_add' p q := by
    apply Complex.ext <;> simp <;> ring
  map_smul' r p := by
    apply Complex.ext <;> simp <;> ring
  left_inv p := by
    have h := sqrt_ne
    apply Prod.ext <;> dsimp <;> field_simp
    ring
  right_inv z := by
    have h := sqrt_ne
    apply Complex.ext <;> dsimp <;> field_simp
    ring

/-- The triangular lattice in Cartesian coordinates. -/
def E : (ℝ × ℝ) ≃L[ℝ] ℂ := axial.toContinuousLinearEquiv

theorem E_re (p : ℝ × ℝ) : (E p).re = p.1 + p.2 / 2 := rfl
theorem E_im (p : ℝ × ℝ) : (E p).im = Real.sqrt 3 * p.2 / 2 := rfl

/-- Twice the squared length is the sum of squares of the three coordinates. -/
theorem E_norm_sq (p : ℝ × ℝ) :
    ‖E p‖ ^ 2 = (p.1 ^ 2 + p.2 ^ 2 + (-p.1 - p.2) ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, E_re, E_im]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination p.2 ^ 2 / 4 * h

def X : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp E.symm.toContinuousLinearMap
def Y : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp E.symm.toContinuousLinearMap
def Z : ℂ →L[ℝ] ℝ := -X - Y

@[simp] theorem X_E (p : ℝ × ℝ) : X (E p) = p.1 := by
  change (E.symm (E p)).1 = _
  rw [E.symm_apply_apply]

@[simp] theorem Y_E (p : ℝ × ℝ) : Y (E p) = p.2 := by
  change (E.symm (E p)).2 = _
  rw [E.symm_apply_apply]

theorem Z_eq (z : ℂ) : Z z = - X z - Y z := rfl

@[simp] theorem Z_E (p : ℝ × ℝ) : Z (E p) = -p.1 - p.2 := by simp [Z_eq]

theorem X_surj : Function.Surjective X := fun u => ⟨E (u,0), X_E _⟩
theorem Y_surj : Function.Surjective Y := fun u => ⟨E (0,u), Y_E _⟩
theorem Z_surj : Function.Surjective Z := fun u => ⟨E (-u,0), by simp⟩

/-- The intersection of three closed strips, without a normalization of the radius. -/
def H (s : ℝ) : Set ℂ :=
  X ⁻¹' Icc (-s) s ∩ (Y ⁻¹' Icc (-s) s ∩ Z ⁻¹' Icc (-s) s)

theorem H_interior (s : ℝ) : interior (H s) =
    X ⁻¹' Ioo (-s) s ∩ (Y ⁻¹' Ioo (-s) s ∩ Z ⁻¹' Ioo (-s) s) := by
  simp only [H, interior_inter, X.interior_preimage X_surj, Y.interior_preimage Y_surj,
    Z.interior_preimage Z_surj, interior_Icc]

theorem H_closed (s : ℝ) : IsClosed (H s) :=
  (isClosed_Icc.preimage X.continuous).inter
    ((isClosed_Icc.preimage Y.continuous).inter (isClosed_Icc.preimage Z.continuous))

theorem H_convex (s : ℝ) : Convex ℝ (H s) :=
  ((convex_Icc _ _).linear_preimage X.toLinearMap).inter
    (((convex_Icc _ _).linear_preimage Y.toLinearMap).inter
      ((convex_Icc _ _).linear_preimage Z.toLinearMap))

theorem H_closure {s : ℝ} (hs : 0 < s) : closure (interior (H s)) = H s := by
  have ht : (interior (H s)).Nonempty := by
    rw [H_interior]
    exact ⟨0, by simp [hs]⟩
  rw [(H_convex s).closure_interior_eq_closure_of_nonempty_interior ht, (H_closed s).closure_eq]


private theorem root_eq : root 6 = E (0,1) := by
  have h : step 6 = Real.pi / 3 := by norm_num [step]; ring
  rw [root, cis, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [E_re, E_im]

private theorem E_eq (x y : ℝ) : E (x,y) = (x : ℂ) + (y : ℂ) * root 6 := by
  rw [root_eq]
  apply Complex.ext <;> simp [E_re, E_im] <;> ring

private theorem root_sq : root 6 ^ 2 = root 6 - 1 := by
  rw [root_eq, sq]
  apply Complex.ext <;> simp [E_re, E_im]
  · have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith
  · ring

/-- The six corners, listed counterclockwise. -/
def corners : Fin 6 → ℝ × ℝ := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

theorem corners_eq (i : Fin 6) : E (corners i) = root 6 ^ i.val := by
  have h3 : root 6 ^ 3 = -1 := by
    rw [pow_succ, root_sq, sub_mul, ← sq, root_sq]
    ring
  have h4 : root 6 ^ 4 = -root 6 := by rw [pow_succ, h3, neg_one_mul]
  have h5 : root 6 ^ 5 = 1 - root 6 := by
    rw [pow_succ, h4, neg_mul, ← sq, root_sq]
    ring
  fin_cases i <;> norm_num [corners, E_eq, root_sq, h3, h4, h5] <;> ring

private theorem crown_eq : crown 6 1 = Set.range (fun i => E (corners i)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,hr⟩ := (root_primitive (by decide : 0 < 6)).eq_pow_of_pow_eq_one
      (show z ^ 6 = 1 from Eq.trans hz (one_pow _))
    exact ⟨⟨i,hi⟩, (corners_eq _).trans hr⟩
  · rintro ⟨i,rfl⟩
    change E (corners i) ∈ crown 6 1
    rw [corners_eq]
    exact (root_pow_n (by decide : 0 < 6) _).trans (one_pow _).symm

private theorem corner_mem (i : Fin 6) : E (corners i) ∈ frame 6 1 := by
  apply subset_convexHull ℝ _
  rw [crown_eq]
  exact ⟨i,rfl⟩

private theorem zero_mem : (0 : ℂ) ∈ frame 6 1 := by
  have h := (convex_convexHull ℝ (crown 6 1)) (corner_mem 0) (corner_mem 3)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  rw [← map_smul, ← map_smul, ← map_add] at h
  have h0 : (1/2 : ℝ) • corners 0 + (1/2 : ℝ) • corners 3 = 0 := by
    apply Prod.ext <;> norm_num [corners]
  rw [h0, map_zero] at h
  exact h

private theorem in_triangle (i j : Fin 6) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) : E (x • corners i + y • corners j) ∈ frame 6 1 := by
  let a : Fin 3 → ℝ := ![x,y,1-(x+y)]
  let v : Fin 3 → ℂ := ![E (corners i), E (corners j), 0]
  have h : ∑ l, a l • v l ∈ frame 6 1 := by
    apply (convex_convexHull ℝ _).sum_mem
    · intro l _
      fin_cases l <;> simp [a, hx, hy, hxy]
    · simp [a, Fin.sum_univ_succ]
      ring
    · intro l _
      fin_cases l
      · exact corner_mem i
      · exact corner_mem j
      · exact zero_mem
  simpa [a, v, Fin.sum_univ_succ] using h

/-- The strip description is exactly the regular hexagon in the common model. -/
theorem H_one : H 1 = frame 6 1 := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
    simp only [H, mem_inter_iff, mem_preimage, X_E, Y_E, Z_E, mem_Icc] at hz
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · convert in_triangle 0 1 x y hx hy (by linarith [hz.2.2.1]) using 1
      simp [corners]
    · rcases le_total 0 (x+y) with hz' | hz'
      · convert in_triangle 5 0 (-y) (x+y) (by linarith) hz' (by linarith [hz.1.2]) using 1
        congr 1
        apply Prod.ext <;> simp [corners]
      · convert in_triangle 5 4 x (-(x+y)) hx (by linarith) (by linarith [hz.2.1.1]) using 1
        congr 1
        apply Prod.ext <;> simp [corners]
    · rcases le_total 0 (x+y) with hz' | hz'
      · convert in_triangle 2 1 (-x) (x+y) (by linarith) hz' (by linarith [hz.2.1.2]) using 1
        congr 1
        apply Prod.ext <;> simp [corners]
      · convert in_triangle 2 3 y (-(x+y)) hy (by linarith) (by linarith [hz.1.1]) using 1
        congr 1
        apply Prod.ext <;> simp [corners]
    · convert in_triangle 3 4 (-x) (-y) (by linarith) (by linarith) (by linarith [hz.2.2.2]) using 1
      congr 1
      apply Prod.ext <;> simp [corners]
  · apply convexHull_min _ (H_convex _)
    rw [crown_eq]
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> norm_num [H, corners]

theorem H_scale {s : ℝ} (hs : 0 < s) : (fun z : ℂ => (s : ℂ) * z) '' H 1 = H s := by
  have equiv (z : ℂ) : (s : ℂ) * z ∈ H s ↔ z ∈ H 1 := by
    rw [← Complex.real_smul]
    have cast (x : ℝ) : s * x ∈ Icc (-s) s ↔ x ∈ Icc (-1) 1 := by
      simpa using and_congr (mul_le_mul_iff_right₀ hs (b := -1) (c := x))
        (mul_le_mul_iff_right₀ hs (b := x) (c := 1))
    simp only [H, mem_inter_iff, mem_preimage, map_smul, smul_eq_mul, cast]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (equiv w).mpr hw
  · intro hz
    have h : (s : ℂ) * (z / s) = z := by exact mul_div_cancel₀ _ (by exact_mod_cast hs.ne')
    exact ⟨z/s, (equiv _).mp (by rw [h]; exact hz), h⟩

end Poly.HexPlane
