module

public import Poly.TriAxisSweep
public import Poly.TriAxisTrace

@[expose] public section

/-! The total width of contacts on a lower supporting line is at most
the length of the horizontal section through that line. -/
noncomputable section
namespace Poly.TriAxis
open Set Hepta Complex Function

variable {P : Set ℂ} {t : ℝ}

private theorem tip_in (hp : Region P) {z : ℂ} (h : tip P z 2 ≠ 0) : z ∈ P := by
  by_contra hn
  have hh (d e : ℂ) : ¬ Touch P z d e := fun q => hn (q.ray hp.closed).1
  exact h (by simp only [tip,jump,bit_false (hh _ _),sub_self,add_zero,neg_zero])

theorem width_bound (hp : Region P) (hs : P ⊆ T) (ht : ∀ z ∈ P, t ≤ z.im)
    (hu : t ≤ 1) : (J P).coeff t ≤ 1 - t := by
  classical
  let g := fun x => tip P (point t x) 2
  have hg : HasFiniteSupport g := (hp.finite_tip two_ne_zero).comp_of_injective (g := point t) (point_inj t)
  let S := (show (support g).Finite from hg).toFinset
  have hS : ∀ x, x ∈ S ↔ g x ≠ 0 := fun _ => hg.mem_toFinset
  have he : (J P).coeff t = ∑ x ∈ S, (g x : ℝ)*(x/2) := by
    rw [J_coeff hp,finsum_eq_sum_of_support_subset _ (s := S.image (point t)),
      Finset.sum_image (point_inj t).injOn]
    · exact Finset.sum_congr rfl fun x _ => by simp [g]
    intro z hz
    by_cases hzt : z.im = t
    · have ht' : tip P z 2 ≠ 0 := fun h => hz (by simp [h])
      have hpz : point t z.re = z := Complex.ext rfl hzt.symm
      exact Finset.mem_image.mpr ⟨z.re,(hS _).mpr (by unfold g; rwa [hpz]),hpz⟩
    · exact (hz (ite_eq_right hzt)).elim
  have hb (x : ℝ) (hx : x ∈ S) : t-1 ≤ x ∧ x ≤ 1-t :=
    ((mem_triangle _).mp (hs (tip_in hp ((hS x).mp hx)))).2
  have h₁ : trace P t (t-1-1) = 0 := by
    by_contra h
    have h' := ((mem_triangle _).mp (hs (trace_ray hp h).1)).2.1
    simp only [point_im,point_re] at h'
    linarith
  have h₂ : trace P t (1-t) = 0 := by
    by_contra h
    obtain ⟨_,y,hy,hy'⟩ := trace_ray hp h
    have h' := ((mem_triangle _).mp (hs hy')).2.2
    simp only [point_im,point_re] at h'
    linarith
  have htr (x : ℝ) : trace P t x ≤ 1 := by unfold trace bit; split <;> omega
  have hh := sweep_bound S (trace P t) g (by linarith : t-1 ≤ 1-t)
    (fun x hx => (hS x).mpr hx) hb htr h₁ h₂ (trace_right hp t) (trace_left hp ht)
  rw [he]
  linarith

end Poly.TriAxis
