module

public import Poly.SignedFlowRoute

@[expose] public section

/-! Extract all the signed jump paths from the identity in §2.
Only degenerate triangles may be discarded, and only on lines. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex Winding
open scoped Classical

theorem shift_tri (a b c d x : ℂ) :
    x+d ∈ tri (a+d) (b+d) (c+d) ↔ x ∈ tri a b c := by
  let f := (AffineEquiv.constVAdd ℝ ℂ d).toAffineMap
  have hf (z : ℂ) : f z = z+d := add_comm ..
  have he : f '' tri a b c = tri (a+d) (b+d) (c+d) := by
    rw [tri,AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton,
      hf,hf,hf,tri]
  rw [← he,mem_image]
  constructor
  · rintro ⟨z,hz,he⟩
    rw [hf,add_left_inj] at he
    rwa [← he]
  · exact fun h => ⟨x,h,hf x⟩

theorem translate_tri (a b c d : ℂ) :
    translate d (chi (tri a b c)) = chi (tri (a+d) (b+d) (c+d)) := by
  funext x
  have h := shift_tri a b c d (x-d)
  rw [sub_add_cancel] at h
  simp only [translate,chi,h]

theorem orbit_off (n : ℕ) {f g : Fn} (h : Off (fun z => f z = g z)) :
    Off (fun z => orbit n f z = orbit n g z) := by
  have h' : f-g ∈ null := h.mono fun z hz => sub_eq_zero.mpr hz
  have h'' := orbit_null n h'
  rw [map_sub] at h''
  exact Off.mono h'' (fun z hz => sub_eq_zero.mp hz)

namespace Graph
variable {n p q j k R : ℕ} {M : ℝ} {G : Graph n p q}
variable [NeZero n] [NeZero p] [NeZero q] (H : G.Folding M k R)

include H in
theorem Folding.oneJump {Γ : AddSubgroup ℂ} (u : Jump Γ) (hd : u.t ∈ G.disk j)
    (hs : Uniform.support u ⊆ Metric.closedBall (0:ℂ) M) :
    ∃ f : Fn, Sends G (testBound n p q j k R) (patchBound n p q j k R) (G.merge k f) ∧
      Off (fun z => orbit n f z = u.term n z) := by
  obtain ⟨K,hK,hm,he⟩ := test_tri u.a u.b u.c
  refine ⟨chi K - translate u.t (chi K),H.jump hd hm ?_,?_⟩
  · intro x hx
    have hy := (shift_tri _ _ _ u.t x).mpr (hK hx)
    exact ⟨by simpa using hs (Or.inl (hK hx)),by simpa using hs (Or.inr hy)⟩
  · simp_rw [← Jump.term_eq]
    apply orbit_off
    rw [Jump.diff,← translate_tri]
    exact (he.and (off_shift he u.t)).mono (fun z hz => congrArg₂ (· - ·) hz.1 hz.2)

include H in
/-- After supplying the common step and support bounds, the outer
index count is the only multiplier of the per-route patch bound. -/
theorem Folding.jumps {Γ : AddSubgroup ℂ} {ι : Type} [Fintype ι]
    (u : ι → Jump Γ) (c : ι → ℤ)
    (hc : ∀ i, |c i| ≤ 1 ∧ Uniform.support (u i) ⊆ Metric.closedBall (0:ℂ) M ∧
      Uniform.Reach n G.s j (u i).t)
    (he : Off (fun z => imbalance n p q z = ∑ i, c i * (u i).term n z)) :
    ∃ f : Fn, Sends G (testBound n p q j k R) (Fintype.card ι * patchBound n p q j k R)
      (G.merge k f) ∧ Off (fun z => orbit n f z = imbalance n p q z) := by
  choose a ha h using fun i => H.oneJump (u i) (disk_reach (hc i).2.2) (hc i).2.1
  refine ⟨∑ i, c i • a i,?_,?_⟩
  · simp only [map_sum,map_zsmul]
    rw [← Finset.card_univ]
    exact Sends.sum _ (fun i _ => (ha i).small (hc i).1)
  · apply (he.and (Off.all h)).mono
    intro z hz
    simp only [hz.1,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,hz.2]
    simp

end Graph

end Poly.Signed.Flow
