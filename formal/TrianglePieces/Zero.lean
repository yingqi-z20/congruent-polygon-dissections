module

public import TrianglePieces.Centers
public import Poly.RotationProbe

@[expose] public section

/-! Equality in the elementary triangle bound forces a common centre.
The centre is never a triangle vertex in this case, so each copy takes
at least one of two opposite infinitesimal probes. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta TriGrid HalfOdd Filter Topology Winding
open scoped Classical Real

variable {a b c : ℂ} {n k t : ℕ}

private theorem not_both (h : 0 < ccw a b c) (hb : b ≠ 0)
    (he : det (b-a) (0-a) = 0) (hf : det (c-b) (0-b) = 0) : False := by
  have hs := det_sum a b c 0
  have hi : (a.im)*det (c-b) (0-b) + (b.im)*det (a-c) (0-c) +
      (c.im)*det (b-a) (0-a) = 0 := by
    simp only [det,sub_re,sub_im,zero_re,zero_im]
    ring
  have hr := det_re a b c 0
  simp only [he,hf,zero_re,sub_zero,mul_zero,zero_add,add_zero] at hs hr hi
  have hd : det (a-c) (0-c) ≠ 0 := hs.trans_ne h.ne'
  exact hb (Complex.ext ((mul_eq_zero.mp hr).resolve_right hd)
    ((mul_eq_zero.mp hi).resolve_right hd))

private theorem two_sides (h : 0 < ccw a b c) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : 0 ∈ TriGrid.tri a b c) :
    ∀ᶠ w in 𝓝 (0:ℂ), w ∈ TriGrid.tri a b c ∨ -w ∈ TriGrid.tri a b c := by
  have h' : 0 < ccw b c a := by rwa [ccw_rot]
  have h'' : 0 < ccw c a b := by rwa [ccw_rot]
  have he (x y : ℂ) :
      ∀ᶠ w in 𝓝 (0:ℂ), 0 < det (y-x) (0-x) →
        0 < det (y-x) (w-x) ∧ 0 < det (y-x) (-w-x) := by
    by_cases hh : 0 < det (y-x) (0-x)
    · have hm := (continuous_det (y-x) x).continuousAt.eventually_const_lt hh
      have hm' := (show Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) by
        simpa using (continuous_neg.continuousAt (x := (0:ℂ))).tendsto).eventually hm
      exact (hm.and hm').mono fun _ hw _ => hw
    exact Eventually.of_forall fun _ hh' => (hh hh').elim
  have hsum (x y w : ℂ) : det (y-x) (w-x) + det (y-x) (-w-x) = 2*det (y-x) (0-x) := by
    simp only [det,sub_re,sub_im,neg_re,neg_im,zero_re,zero_im]
    ring
  obtain ⟨h₁,h₂,h₃⟩ := (mem_tri h).mp hz
  filter_upwards [he a b,he b c,he c a] with w hw₁ hw₂ hw₃
  rw [show TriGrid.tri a b c = Winding.tri a b c from rfl,mem_tri h,mem_tri h]
  rcases h₁.eq_or_lt with h₁|h₁
  · obtain ⟨p,q⟩ := hw₂ (h₂.lt_of_ne (fun e => not_both h hb h₁.symm e.symm))
    obtain ⟨r,s⟩ := hw₃ (h₃.lt_of_ne (fun e => not_both h'' ha e.symm h₁.symm))
    rcases le_or_gt 0 (det (b-a) (w-a)) with l|l
    · exact .inl ⟨l,p.le,r.le⟩
    · exact .inr ⟨by linarith [hsum a b w],q.le,s.le⟩
  obtain ⟨p,q⟩ := hw₁ h₁
  rcases h₂.eq_or_lt with h₂|h₂
  · obtain ⟨r,s⟩ := hw₃ (h₃.lt_of_ne (fun e => not_both h' hc h₂.symm e.symm))
    rcases le_or_gt 0 (det (c-b) (w-b)) with l|l
    · exact .inl ⟨p.le,l,r.le⟩
    · exact .inr ⟨q.le,by linarith [hsum b c w],s.le⟩
  obtain ⟨r,s⟩ := hw₂ h₂
  rcases le_or_gt 0 (det (a-c) (w-c)) with l|l
  · exact .inl ⟨p.le,r.le,l⟩
  · exact .inr ⟨q.le,s.le,by linarith [hsum c a w]⟩

theorem Tri.probes (T : Tri) (hz : 0 ∈ T.body) (ho : 0 ∉ T.pts) :
    Touch T.body 0 1 I ∨ Touch T.body 0 (-1) (-I) := by
  have hn (x) (hx : x ∈ T.pts) : x ≠ 0 := by intro e; exact ho (e ▸ hx)
  have h : ∀ᶠ w in 𝓝 (0:ℂ), w ∈ T.body ∨ -w ∈ T.body := by
    have ha := hn T.a (by simp [pts])
    have hb := hn T.b (by simp [pts])
    have hc := hn T.c (by simp [pts])
    rcases ccw_or T.thick with hp|hp
    · exact two_sides hp ha hb hc hz
    unfold body TriGrid.tri at hz ⊢
    rw [pair_comm T.b] at hz
    simp only [pair_comm T.b T.c]
    exact two_sides hp ha hc hb hz
  have hh := (h.filter_mono (Rotation.probe_le 0 1 I)).frequently
  rcases frequently_or_distrib.mp hh with hx|hx
  · exact .inl hx
  apply Or.inr
  simp only [Touch,probe,frequently_bind,frequently_map,zero_add,smul_neg,neg_add] at hx ⊢
  exact hx

namespace Diagram
variable (A : Diagram n k t)

private theorem unique_center (hn : 3 ≤ n) (he : k*t = n-2) (i j : Fin k) :
    A.center i = A.center j := by
  by_contra h
  have hs : A.V ⊆ A.shared i j :=
    fun x hx => Finset.mem_filter.mpr ⟨hx,A.no_extra hn he i hx,A.no_extra hn he j hx⟩
  let l : Fin t := ⟨0,(A.positive hn).2⟩
  have h' := (Finset.card_le_card ((A.subV l).trans hs)).trans (A.shared_card (by omega) h)
  rw [Tri.card] at h'
  omega

include A in
theorem no_zero (hn : 3 ≤ n) (hk : 3 ≤ k) (he : k*t = n-2) : False := by
  have hm (i : Fin k) : (0:ℂ) ∈ A.D.part i := by
    obtain ⟨j,x,hx,hz⟩ := A.D.covered (sec_origin_mem hn)
    have h : x = A.center j := by rw [center,← hz,IsometryEquiv.symm_apply_apply]
    rw [A.unique_center hn he j i] at h
    exact ⟨x,hx,by rw [h,center,IsometryEquiv.apply_symm_apply]⟩
  have hp (i : Fin k) : Touch (A.D.part i) 0 1 I ∨ Touch (A.D.part i) 0 (-1) (-I) := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((A.part_tile i).cover.symm ▸ hm i :
      (0:ℂ) ∈ ⋃ j, (A.placed i j).body)
    have ho : 0 ∉ (A.placed i j).pts := by
      rw [placed,Tri.move_pts]
      rintro hz
      obtain ⟨x,hx,he'⟩ := Finset.mem_image.mp hz
      have ht := A.no_extra hn he i (A.subV j hx)
      rw [he'] at ht
      exact crown_ne ((mem_verts (by omega)).mp ht) (by omega) one_ne_zero rfl
    exact ((A.placed i j).probes hj ho).imp (fun h => h.mono fun _ hw =>
      (A.part_tile i).sub j hw) (fun h => h.mono fun _ hw => (A.part_tile i).sub j hw)
  have hle (i) : (1:ℤ) ≤ bit (Touch (A.D.part i) 0 1 I) +
      bit (Touch (A.D.part i) 0 (-1) (-I)) := by
    rcases hp i with h|h <;> simp only [bit_true h] <;> unfold bit <;> split <;> decide
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
  rw [Finset.sum_add_distrib,sum_bit A.D.part A.D.region A.D.apart A.D.cover 0 (by simp),
    sum_bit A.D.part A.D.region A.D.apart A.D.cover 0 (by simp),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  unfold bit at h
  split_ifs at h <;> omega

end Diagram
end Poly.Pieces
