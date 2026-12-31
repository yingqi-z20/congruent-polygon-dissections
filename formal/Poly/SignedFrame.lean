module

public import Poly.SignedOrbit
public import Poly.SignedRadius

@[expose] public section

/-! The sum of the closed sector indicators agrees with the polygon
indicator off finitely many lines, including the radial seams. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex Winding
open scoped Classical

variable {a b c s : ℂ} {n : ℕ}

theorem off_tri (hp : 0 < det (b-a) (c-a)) :
    Off (fun z => z ∈ tri a b c → z ∈ interior (tri a b c)) := by
  apply (Off.good hp).mono
  intro z hg hz
  let K := {w : ℂ | 0 < det (b-a) (w-a)} ∩
    ({w : ℂ | 0 < det (c-b) (w-b)} ∩ {w : ℂ | 0 < det (a-c) (w-c)})
  have ho : IsOpen K := (isOpen_lt continuous_const (continuous_det _ _)).inter
    ((isOpen_lt continuous_const (continuous_det _ _)).inter
      (isOpen_lt continuous_const (continuous_det _ _)))
  have hs : K ⊆ tri a b c := fun _ hw =>
    (mem_tri hp).mpr ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hg
  obtain ⟨g₁,g₂,g₃⟩ := (mem_tri hp).mp hz
  exact interior_maximal hs ho ⟨lt_of_le_of_ne g₁ h₁.symm,
    lt_of_le_of_ne g₂ h₂.symm,lt_of_le_of_ne g₃ h₃.symm⟩

theorem tiling_chi {ι : Type*} [Fintype ι] {S : Set ℂ} {P : ι → Set ℂ}
    (ht : Tiling S P) (ho : ∀ i, Off (fun z => z ∈ P i → z ∈ interior (P i))) :
    Off (fun z => (∑ i, chi (P i)) z = chi S z) := by
  apply (Off.all ho).mono
  intro z hz
  rw [Finset.sum_apply]
  by_cases h : z ∈ S
  · have hu := h
    rw [← ht.cover] at hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    rw [Fintype.sum_eq_single i]
    · simp [chi,h,hi]
    intro j hj
    exact ite_eq_right fun h' => disjoint_left.mp (ht.apart hj) (hz j h') (hz i hi)
  · rw [show chi S z = 0 from ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => h (ht.sub i hi)

theorem orbit_frame (R : AddSubgroup Fn) (hn : 3 ≤ n) (hs : s ≠ 0) :
    project R (orbit n (chi (W n s))) = piece R (frame n s) := by
  have he (i : Fin n) : push (root n^i.val) (chi (W n s)) =
      chi (tri 0 (s*root n^i.val) (s*root n^(i.val+1))) := by
    rw [W,push_tri (pow_ne_zero _ (sec_root_ne _)),mul_zero,pow_succ]
    congr 2 <;> ring
  rw [orbit_apply]
  simp_rw [he]
  exact project_off R (tiling_chi (frame_fan hn hs) (fun i => off_tri (fan_pos_zero hn hs i)))

theorem frame_subset (hn : 3 ≤ n) {r : ℝ} (hr : 1 ≤ r) : frame n 1 ⊆ frame n (r:ℂ) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hs := ofReal_ne_zero.mpr hp.ne'
  have h0 : 0 ∈ frame n (r:ℂ) :=
    (frame_fan hn hs).sub ⟨0,by omega⟩ (subset_convexHull ℝ _ (by simp))
  intro z hz
  have hu : (r:ℂ)*z ∈ frame n (r:ℂ) := by
    rw [← scale_frame n hs]
    exact mem_image_of_mem _ hz
  have hm := (convex_convexHull ℝ (crown n (r:ℂ))) hu h0
    (inv_pos.mpr hp).le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) (by ring)
  rwa [smul_zero,add_zero,real_smul,ofReal_inv,inv_mul_cancel_left₀ hs] at hm

theorem chi_diff {P S : Set ℂ} (h : P ⊆ S) : chi (S \ P) = chi S - chi P := by
  funext z
  by_cases hz : z ∈ P
  · simp [chi,hz,h hz]
  · simp [chi,hz]

end Poly.Signed
