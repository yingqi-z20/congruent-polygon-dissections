module

public import Poly.WindingBasic

@[expose] public section

/-! Oriented areas give barycentric coordinates for a positively
oriented triangle, including all three closed edges. -/

noncomputable section
namespace Poly.Winding
open Set Hepta Complex

variable {a b c z : ℂ}

theorem det_rotate (a b c : ℂ) : det (c-b) (a-b) = det (b-a) (c-a) := by
  simp only [det,sub_re,sub_im]
  ring

theorem det_sum (a b c z : ℂ) :
    det (b-a) (z-a) + det (c-b) (z-b) + det (a-c) (z-c) = det (b-a) (c-a) := by
  simp only [det,sub_re,sub_im]
  ring

theorem det_re (a b c z : ℂ) :
    (a.re-z.re)*det (c-b) (z-b) + (b.re-z.re)*det (a-c) (z-c) +
      (c.re-z.re)*det (b-a) (z-a) = 0 := by
  simp only [det,sub_re,sub_im]
  ring

theorem continuous_det (d p : ℂ) : Continuous (fun z => det d (z-p)) := by
  unfold det
  fun_prop

theorem tri_rotate (a b c : ℂ) : tri b c a = tri a b c := by
  have he : ({b,c,a} : Set ℂ) = {a,b,c} := by ext; simp; tauto
  rw [tri,tri,he]

private theorem edge_nonneg (hp : 0 < det (b-a) (c-a)) (hz : z ∈ tri a b c) :
    0 ≤ det (b-a) (z-a) := by
  let K := {x | 0 ≤ det (b-a) (x-a)}
  have hs : ({a,b,c} : Set ℂ) ⊆ K := by
    rintro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · simp [K,det]
    · simp [K,det,mul_comm]
    · exact hp.le
  have hc : Convex ℝ K := by
    intro x hx y hy s t ha hb he
    have h : det (b-a) (s • x + t • y-a) =
        s * det (b-a) (x-a) + t * det (b-a) (y-a) := by
      simp only [det,sub_re,sub_im,add_re,add_im,smul_re,smul_im,smul_eq_mul]
      linear_combination ((b.re-a.re)*a.im - (b.im-a.im)*a.re) * he
    exact h.ge.trans' (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  exact convexHull_min hs hc hz

/-- A point of a positively oriented triangle is to the left of
each directed edge. Conversely, the signed areas yield convex weights. -/
theorem mem_tri (hp : 0 < det (b-a) (c-a)) :
    z ∈ tri a b c ↔
      0 ≤ det (b-a) (z-a) ∧ 0 ≤ det (c-b) (z-b) ∧ 0 ≤ det (a-c) (z-c) := by
  constructor
  · intro hz
    have hp' : 0 < det (c-b) (a-b) := by rwa [det_rotate]
    have hp'' : 0 < det (a-c) (b-c) := by rwa [det_rotate]
    refine ⟨edge_nonneg hp hz,edge_nonneg hp' ?_,edge_nonneg hp'' ?_⟩
    · rwa [tri_rotate a b c]
    · rwa [tri_rotate b c a,tri_rotate a b c]
  · rintro ⟨h₁,h₂,h₃⟩
    let D := det (b-a) (c-a)
    let r := det (c-b) (z-b)/D
    let s := det (a-c) (z-c)/D
    let t := det (b-a) (z-a)/D
    have hr : 0 ≤ r := div_nonneg h₂ hp.le
    have hs : 0 ≤ s := div_nonneg h₃ hp.le
    have ht : 0 ≤ t := div_nonneg h₁ hp.le
    have hD : D ≠ 0 := hp.ne'
    have hsum : r + s + t = 1 := by
      unfold r s t
      rw [← add_div,← add_div,div_eq_iff hD,one_mul]
      exact (add_comm _ _).trans ((add_assoc _ _ _).symm.trans (det_sum a b c z))
    have h := (convex_convexHull ℝ ({a,b,c} : Set ℂ)).sum_mem
      (t := Finset.univ) (w := ![r,s,t]) (z := ![a,b,c])
      (by intro i _; fin_cases i <;> simp [hr,hs,ht])
      (by rw [Fin.sum_univ_three]; exact hsum)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    rw [Fin.sum_univ_three] at h
    change r • a + s • b + t • c ∈ tri a b c at h
    have hpoint : r • a + s • b + t • c = z := by
      apply Complex.ext <;>
        simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul,r,s,t] <;>
        field_simp <;> simp only [D,det,sub_re,sub_im] <;> ring
    rwa [hpoint] at h

theorem tri_cell (hp : 0 < det (b-a) (c-a)) : Cell (tri a b c) := by
  refine ⟨⟨_,?_,rfl⟩,?_⟩
  · simp
  let K := {z : ℂ | 0 < det (b-a) (z-a)} ∩
    ({z : ℂ | 0 < det (c-b) (z-b)} ∩ {z : ℂ | 0 < det (a-c) (z-c)})
  have ho : IsOpen K := (isOpen_lt continuous_const (continuous_det _ _)).inter
    ((isOpen_lt continuous_const (continuous_det _ _)).inter
      (isOpen_lt continuous_const (continuous_det _ _)))
  have hs : K ⊆ tri a b c := fun _ hz =>
    (mem_tri hp).mpr ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩
  refine ⟨(a+b+c)/3,interior_maximal hs ho ?_⟩
  simp only [K,mem_inter_iff,mem_ofPred_eq,det,sub_re,sub_im,add_re,add_im,
    div_ofNat_re,div_ofNat_im] at hp ⊢
  exact ⟨by linarith,by linarith,by linarith⟩

end Poly.Winding
