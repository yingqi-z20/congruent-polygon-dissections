module

public import Poly.CommonGapNear

@[expose] public section

/-! Normalize a nearly diametral admissible pair by a mother symmetry.
A conjugation first makes the linear part a rotation. Swapping the two
images when necessary then lets us match any prescribed ordered diameter
using a rotation of the polygon. -/

noncomputable section
namespace Poly.TwoCenters.Gap
open Set Hepta Complex
open scoped ComplexConjugate
variable {n : ℕ} {w v W V q p u z y : ℂ} {r : ℝ}

private def fits (n : ℕ) (q p u z : ℂ) : Prop :=
  p + u*z ∈ frame n 1 ∧ p + u*(q+q-z) ∈ frame n 1

private theorem direct (n : ℕ) (g : Iso) (q : ℂ) :
    ∃ p u, ‖u‖ = 1 ∧ ∀ z ∈ admissible n q g, fits n q p u z := by
  obtain ⟨u,b,hg⟩ := iso_form g
  cases b
  · refine ⟨g 0, u, Circle.norm_coe _, fun z h => ?_⟩
    unfold fits
    exact ⟨(hg z) ▸ h.1, (hg (q+q-z)) ▸ h.2⟩
  · have hc {x : ℂ} (hx : g x ∈ frame n 1) : conj (g 0) + conj (u:ℂ)*x ∈ frame n 1 := by
      have hm : conj (g x) ∈ Hepta.flip (frame n 1) := mem_image_of_mem _ hx
      simpa [flip_frame, hg x] using hm
    exact ⟨conj (g 0), conj (u:ℂ), by rw [norm_conj, Circle.norm_coe], fun _ h =>
      ⟨hc h.1, hc h.2⟩⟩

private theorem matching (hn : 0 < n)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hW : W ∈ crown n 1) (hV : V ∈ crown n 1)
    (he : dist W V = dist w v) : W * conj V = w * conj v ∨ V * conj W = w * conj v := by
  have h₁ := crown_unit hn norm_one hw
  have h₂ := crown_unit hn norm_one hv
  have h₃ := crown_unit hn norm_one hW
  have h₄ := crown_unit hn norm_one hV
  have hr : (W*conj V).re = (w*conj v).re := by
    have h := congrArg (· ^ (2:ℕ)) he
    rw [dist_sq, dist_sq, h₁, h₂, h₃, h₄] at h
    linarith
  have h : normSq (W*conj V) = normSq (w*conj v) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, norm_mul, norm_mul,
      norm_conj, norm_conj, h₁, h₂, h₃, h₄]
  rw [normSq_apply, normSq_apply, hr, add_right_inj] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using h :
      (W*conj V).im ^ 2 = (w*conj v).im ^ 2) with hi | hi
  · exact .inl (Complex.ext hr hi)
  right
  rw [show V * conj W = conj (W * conj V) by rw [map_mul, conj_conj, mul_comm]]
  exact Complex.ext hr (by rw [conj_im, hi, neg_neg])

private theorem rotor (hn : 0 < n)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hW : W ∈ crown n 1) (hV : V ∈ crown n 1)
    (he : W * conj V = w * conj v) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ MapsTo (a * ·) (frame n 1) (frame n 1) ∧ a*W = w ∧ a*V = v := by
  have hnW := crown_ne hW hn one_ne_zero
  let a := w/W
  have hu : ‖a‖ = 1 := by
    rw [show a = w/W from rfl, norm_div, crown_unit hn norm_one hw, crown_unit hn norm_one hW,
      div_one]
  have ha : a*W = w := div_mul_cancel₀ _ hnW
  have hb : a*V = v := by
    have e₁ : V*conj V = 1 := by
      rw [mul_conj, ← Complex.sq_norm, crown_unit hn norm_one hV]
      simp
    have e₂ : v*conj v = 1 := by
      rw [mul_conj, ← Complex.sq_norm, crown_unit hn norm_one hv]
      simp
    unfold a
    rw [div_mul_eq_mul_div, div_eq_iff hnW]
    linear_combination -v * V * he + v * W * e₁ - w * V * e₂
  refine ⟨a,hu,?_,ha,hb⟩
  let c : Circle := ⟨a, by
    change a ∈ Metric.sphere (0:ℂ) 1
    rwa [Metric.mem_sphere, dist_zero_right]⟩
  let g := (rotation c).toIsometryEquiv
  have h0 : g 0 = 0 := mul_zero _
  have hm : g W ∈ crown n 1 := by
    change a*W ∈ crown n 1
    rwa [ha]
  exact image_subset_iff.mp (crown_motion hn g h0 hW hm).subset

private theorem align (hn : 0 < n)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hW : W ∈ crown n 1) (hV : V ∈ crown n 1)
    (he : W * conj V = w * conj v) (hu : ‖u‖ = 1)
    (h₁ : dist (p+u*z) W ≤ r) (h₂ : dist (p+u*(q+q-z)) V ≤ r) (hy : fits n q p u y) :
    ∃ t a : ℂ, ‖a‖ = 1 ∧ dist (t+a*z) w ≤ r ∧ dist (t+a*(q+q-z)) v ≤ r ∧
      t+a*(q+q-y) ∈ frame n 1 := by
  obtain ⟨b,hb,hm,hbw,hbv⟩ := rotor hn hw hv hW hV he
  refine ⟨b*p,b*u,by rw [norm_mul,hb,hu,one_mul],?_,?_,?_⟩
  · rwa [← hbw, mul_assoc, ← mul_add, dist_eq_norm, ← mul_sub, norm_mul, hb, one_mul,
      ← dist_eq_norm]
  · rwa [← hbv, mul_assoc, ← mul_add, dist_eq_norm, ← mul_sub, norm_mul, hb, one_mul,
      ← dist_eq_norm]
  · rw [mul_assoc, ← mul_add]
    exact hm hy.2

/-- A nearly maximal pair can be aligned with the ordered chord w,v.
The same normalization is used on the second admissible point y. -/
theorem normalize (hn : 3 ≤ n) (ho : Odd n)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hd : dist w v = 2*s n)
    (hr : 0 ≤ r) (hr' : r ≤ 2*delta n) (hl : s n-r ≤ dist z q)
    {g : Iso} (hz : z ∈ admissible n q g) (hy : y ∈ admissible n q g) :
    ∃ t a : ℂ, ‖a‖ = 1 ∧ dist (t+a*z) w ≤ K n*r ∧ dist (t+a*(q+q-z)) v ≤ K n*r ∧
      t+a*(q+q-y) ∈ frame n 1 := by
  obtain ⟨p,u,hu,h⟩ := direct n g q
  have hx := h z hz
  have hdist : 2*s n-2*r ≤ dist (p+u*z) (p+u*(q+q-z)) := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub u,
      show z - (q+q-z) = 2*(z-q) by ring, norm_mul, hu, one_mul,
      norm_mul, Complex.norm_ofNat, ← dist_eq_norm]
    linarith
  obtain ⟨W,hW,V,hV,he,h₁,h₂⟩ := near_diameter hn ho hx.1 hx.2 hr hr' hdist
  rcases matching ho.pos hw hv hW hV (he.trans hd.symm) with hm | hm
  · exact align ho.pos hw hv hW hV hm hu h₁ h₂ (h y hy)
  · have swap (x : ℂ) : p + u*(q+q) + (-u)*x = p+u*(q+q-x) := by ring
    have swap' (x : ℂ) : p + u*(q+q) + (-u)*(q+q-x) = p+u*x := by ring
    refine align (p := p+u*(q+q)) (u := -u) ho.pos hw hv hV hW hm
      (by rw [norm_neg, hu]) (by rwa [swap]) (by rwa [swap']) ?_
    rw [fits, swap', swap]
    exact (h y hy).symm

end Poly.TwoCenters.Gap
