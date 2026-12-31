module

public import Poly.TriGrid
public import Poly.LineBalance

@[expose] public section

/-! A convenient affine model of the triangle and the endpoint jumps
along its three sides. The base runs from -1 to 1, and the apex is i. -/
noncomputable section
namespace Poly.TriAxis
open Hepta Complex Set TriGrid
open scoped ComplexConjugate

def T := tri (-1) 1 I
def left : ℂ := -1 - I
def right : ℂ := I - 1

@[simp] theorem left_ne_zero : left ≠ 0 := by
  intro h
  have := congrArg re h
  norm_num [left] at this

@[simp] theorem right_ne_zero : right ≠ 0 := by
  intro h
  have := congrArg re h
  norm_num [right] at this

@[simp] theorem conj_left : conj left = right := by simp [left,right]; ring
@[simp] theorem conj_right : conj right = left := by simp [left,right]; ring

theorem mem_triangle (z : ℂ) :
    z ∈ T ↔ 0 ≤ z.im ∧ z.im - 1 ≤ z.re ∧ z.re ≤ 1 - z.im := by
  constructor
  · let K := {z : ℂ | 0 ≤ z.im ∧ z.im - 1 ≤ z.re ∧ z.re ≤ 1 - z.im}
    have h : ({-1,1,I} : Set ℂ) ⊆ K := by
      rintro z hz
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl <;> norm_num [K]
    have hc : Convex ℝ K := by
      rintro u ⟨hu,hv,hw⟩ v ⟨hu',hv',hw'⟩ a b ha hb he
      simp only [K,mem_ofPred_eq,add_im,add_re,smul_im,smul_re,smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hu'),?_,?_⟩
      · linarith [mul_le_mul_of_nonneg_left hv ha,mul_le_mul_of_nonneg_left hv' hb]
      · linarith [mul_le_mul_of_nonneg_left hw ha,mul_le_mul_of_nonneg_left hw' hb]
    exact fun hz => convexHull_min h hc hz
  · rintro ⟨hy,hx,hx'⟩
    let a := (1-z.im-z.re)/2
    let b := (1-z.im+z.re)/2
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; linarith
    have h := (convex_convexHull ℝ ({-1,1,I} : Set ℂ)).sum_mem
      (t := Finset.univ) (w := ![a,b,z.im]) (z := ![(-1:ℂ),1,I])
      (by intro i _; fin_cases i <;> simp [ha,hb,hy])
      (by simp only [Fin.sum_univ_three]; change a+b+z.im = 1; unfold a b; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simp only [Fin.sum_univ_three] at h
    change a • (-1:ℂ) + b • (1:ℂ) + z.im • I ∈ T at h
    have he : a • (-1:ℂ) + b • (1:ℂ) + z.im • I = z := by
      apply Complex.ext <;> simp [a,b]
      ring
    rwa [he] at h

theorem top_mem : I ∈ T := by simp [mem_triangle]

theorem top_bound {z : ℂ} (hz : z ∈ T) : z.im ≤ 1 := by
  obtain ⟨_,h,h'⟩ := (mem_triangle z).mp hz
  linarith

theorem at_top {z : ℂ} (hz : z ∈ T) (he : z.im = 1) : z = I := by
  obtain ⟨_,h,h'⟩ := (mem_triangle z).mp hz
  apply Complex.ext
  · rw [I_re]
    linarith
  · exact he

theorem T_thick : (interior T).Nonempty := by
  let K := {z : ℂ | 0 < z.im ∧ z.im - 1 < z.re ∧ z.re < 1 - z.im}
  have ho : IsOpen K := by
    change IsOpen ({z : ℂ | 0 < z.im} ∩
      ({z : ℂ | z.im - 1 < z.re} ∩ {z : ℂ | z.re < 1 - z.im}))
    apply IsOpen.inter (isOpen_lt continuous_const continuous_im)
    apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have hs : K ⊆ T := fun z hz => (mem_triangle z).mpr ⟨le_of_lt hz.1,le_of_lt hz.2.1,
    le_of_lt hz.2.2⟩
  exact ⟨I/2,interior_maximal hs ho (by norm_num [K])⟩

theorem T_body : Body T := (triangle_cell T_thick).body

private theorem tip_triangle {x d p : ℂ} (he : T = convexHull ℝ {x,x+d,p})
    (h : 0 < ((p-x)/d).im) (z : ℂ) :
    tip T z d = bit (z = x+d) - bit (z = x) := by
  have hd : d ≠ 0 := by intro hh; simp [hh] at h
  have hu : height d x < height d p := by
    rw [← sub_pos,← map_sub]
    exact h
  have hv : height d (x+d) = height d x := by simp
  have hx : x ∈ T := by rw [he]; exact subset_convexHull ℝ _ (by simp)
  have hp : p ∈ T := by rw [he]; exact subset_convexHull ℝ _ (by simp)
  have hx' : x+d ∈ T := by rw [he]; exact subset_convexHull ℝ _ (by simp)
  have hl : Low T x d := by
    rw [he]
    have hs : ({x,x+d,p} : Set ℂ) ⊆ {w | height d x ≤ height d w} := by
      simp [insert_subset_iff,hv,hu.le]
    exact fun _ hz => convexHull_min hs (convex_halfSpace_ge (height d).isLinear _) hz
  have hs (w : ℂ) (hw : w ∈ T) (e : height d w = height d x) :
      w ∈ segment ℝ x (x+d) := by
    rw [← convexHull_pair]
    rw [he] at hw
    apply convexHull_mono _ (cut_hull (fun v h => hl v (he ▸ subset_convexHull ℝ _ h)) hw e)
    rintro v ⟨h',h''⟩
    simp only [mem_insert_iff,mem_singleton_iff] at h' ⊢
    grind
  have hb : bottom T z (-d) = 0 := by
    by_contra hne
    have hf := bottom_face (neg_ne_zero.mpr hd) hne
    have hmax := hf.low p hp
    rw [he] at hf
    obtain ⟨v,hu',w,hw,hvw,hv',hw'⟩ := hf.vertices
    simp only [height_neg,mem_insert_iff,mem_singleton_iff] at hu' hw hv' hw' hmax
    grind
  rw [tip_body T_body z hd,hb,add_zero,bottom_segment hd hx hl hx' hs]

theorem tip_base (z : ℂ) : tip T z 2 = bit (z = 1) - bit (z = -1) := by
  have h := tip_triangle (x := -1) (d := 2) (p := I) (by norm_num [T,tri])
    (by norm_num) z
  norm_num at h
  exact h

theorem tip_left (z : ℂ) : tip T z left = bit (z = -1) - bit (z = I) := by
  have he : I+left = -1 := by unfold left; ring
  have h := tip_triangle (x := I) (d := left) (p := 1)
    (by rw [he,T,tri,insert_comm I,pair_comm I]) (by norm_num [left,div_im,normSq_apply]) z
  rwa [he] at h

theorem tip_right (z : ℂ) : tip T z right = bit (z = I) - bit (z = 1) := by
  have he : 1+right = I := by unfold right; ring
  have h := tip_triangle (x := 1) (d := right) (p := -1)
    (by rw [he,T,tri,insert_comm (-1:ℂ),pair_comm (-1:ℂ)])
    (by norm_num [right,div_im,normSq_apply]) z
  rwa [he] at h

end Poly.TriAxis
