module

public import Poly.HalfOddFour
public import Poly.OrbitGroupsBasic

@[expose] public section

/-! All symmetry axes and the disconnected-interior consequence
for a four-piece dissection paired by a reflection. -/
noncomputable section
namespace Poly.HalfOdd
open Hepta Set Complex Common OrbitGroups
open scoped ComplexConjugate Classical
variable {n : ℕ} {g : Iso} {P : Set ℂ}

/-- The closed half on the indicated side of the line from the centre
to vertex i. -/
def axisHalf (i : Fin n) (b : Bool) : Set ℂ :=
  frame n 1 ∩ {z | 0 ≤ if b then -(z / root n ^ i.val).im else (z / root n ^ i.val).im}

theorem axisHalf_eq (i : Fin n) (b : Bool) :
    axisHalf i b = sym n (b,i) '' upper n := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h₀ := pow_ne_zero i.val (sec_root_ne n)
  ext z
  obtain ⟨x,rfl⟩ := (sym n (b,i)).surjective z
  rw [(sym n (b,i)).injective.mem_set_image]
  have hf : sym n (b,i) x ∈ frame n 1 ↔ x ∈ frame n 1 := by
    conv_lhs => rw [← sym_frame hn (b,i)]
    exact (sym n (b,i)).injective.mem_set_image
  simp only [axisHalf,upper,mem_inter_iff,hf,mem_ofPred_eq]
  simp only [sym_apply,mul_div_cancel_left₀ _ h₀]
  cases b <;> simp

theorem no_two_in_axis (D : Dissection n 4) (hn : 3 ≤ n) (ho : Odd n) (a : Fin n) (b : Bool)
    {i j : Fin 4} (hi : D.part i ⊆ axisHalf a b) (hj : D.part j ⊆ axisHalf a b) :
    i = j := by
  rw [axisHalf_eq] at hi hj
  exact no_two_in_half D hn ho _ hi hj

theorem no_axis_bisection (hn : 3 ≤ n) (ho : Odd n) (a : Fin n) (b : Bool)
    (hp : Region P) (s t : Iso) (hc : s '' P ∪ t '' P = axisHalf a b)
    (ha : Disjoint (interior (s '' P)) (interior (t '' P))) : False := by
  rw [axisHalf_eq] at hc
  exact no_two_congruent hn ho hp _ _ _ hc ha

private theorem reflection_chart (hn : 3 ≤ n) (ho : Odd n) (hg : g '' frame n 1 = frame n 1)
    (hi : Function.Involutive g) (hne : g ≠ 1) :
    ∃ u : Iso, u '' frame n 1 = frame n 1 ∧ ∀ z, g (u z) = u (conj z) := by
  obtain ⟨⟨b,j⟩,rfl⟩ := sym_exists ho.pos g (center_fixed hn g hg) hg
  let x := root n ^ j.val
  have hx : x^n = 1 := root_pow_n ho.pos _
  cases b
  · have h : x^2 = 1 := by simpa [sym_apply,sq,x] using hi 1
    rcases sq_eq_one_iff.mp h with e|e
    · apply hne.elim
      apply IsometryEquiv.ext
      intro z
      change sym n (false,j) z = z
      simp [sym_apply,show root n ^ j.val = 1 from e]
    · rw [e,ho.neg_pow,one_pow] at hx
      norm_num at hx
  · let k := (n+1)/2
    have hk : k+k = n+1 := by obtain ⟨m,hm⟩ := ho; unfold k; omega
    let y : Circle := ⟨x^k,by
      change x^k ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right]
      simp [x,norm_pow,root]⟩
    have hy : (y:ℂ) * y = x := by
      change x^k * x^k = x
      rw [← pow_add,hk,pow_succ,hx,one_mul]
    let u : Iso := (rotation y).toIsometryEquiv
    have hu (z : ℂ) : u z = (y:ℂ)*z := rfl
    refine ⟨u,crown_motion ho.pos u (by simp [hu]) (x := 1) (by simp [crown]) ?_,?_⟩
    · rw [hu,mul_one]
      change (x^k)^n = 1^n
      rw [← pow_mul,mul_comm,pow_mul,hx,one_pow,one_pow]
    · intro z
      rw [sym_apply,hu,hu]
      change x * conj ((y:ℂ) * z) = (y:ℂ) * conj z
      rw [map_mul,← inv_eq_conj (Circle.norm_coe y),← hy,← mul_assoc,
        mul_inv_cancel_right₀ (Circle.coe_ne_zero y)]

private def transport (D : Dissection n 4) (u : Iso) (hu : u '' frame n 1 = frame n 1) :
    Dissection n 4 where
  P := D.P
  f i := (D.f i).trans u.symm
  shape := D.shape
  thick := D.thick
  cover := by
    have he (i) : ((D.f i).trans u.symm) '' D.P = u.symm '' D.part i :=
      (image_image u.symm (D.f i) D.P).symm
    simp_rw [he]
    rw [← image_iUnion,D.tiling.cover,inverse_image hu]
  apart := by
    intro i j hij
    have he (k) : ((D.f k).trans u.symm) '' D.P = u.symm '' D.part k :=
      (image_image u.symm (D.f k) D.P).symm
    rw [he,he]
    exact (D.tiling.image u.symm).apart hij

private theorem conjugate_pair (D : Dissection n 4) (hn : 3 ≤ n) (ho : Odd n)
    (h : ∀ i, ∃ j, i ≠ j ∧ conj '' D.part i = D.part j) :
    ¬ IsPreconnected (interior D.P) := by
  intro hc
  choose p hp he using h
  have hinj : Function.Injective p := by
    intro i j hij
    apply part_injective D
    apply image_injective.mpr (starRingEnd ℂ).injective
    rw [he,he,hij]
  let A (i) := D.part i ⊆ upper n
  have hrefl : IsometryEquiv.refl ℂ '' upper n = upper n := image_id _
  have hu {i j} (hi : A i) (hj : A j) : i = j :=
    no_two_in_half D hn ho (IsometryEquiv.refl ℂ) (by rw [hrefl]; exact hi) (by rw [hrefl]; exact hj)
  have hs (i) : A i ∨ A (p i) := by
    have hc' : IsPreconnected (interior (D.part i)) := by
      rw [Dissection.part,← iso_int]
      exact hc.image _ (D.f i).continuous.continuousOn
    have hoff (z) (hz : z ∈ interior (D.part i)) : z.im ≠ 0 := by
      intro hz'
      have hx : z ∈ interior (D.part (p i)) := by
        rw [← he]
        change z ∈ interior (conjLIE.toIsometryEquiv '' D.part i)
        rw [← iso_int]
        exact ⟨z,hz,conj_eq_iff_im.mpr hz'⟩
      exact disjoint_left.mp (D.apart (hp i)) hz hx
    by_cases ht : ∀ z ∈ interior (D.part i), 0 ≤ z.im
    · left
      have hs : interior (D.part i) ⊆ upper n :=
        fun z hz => ⟨D.sub i (interior_subset hz),ht z hz⟩
      exact (part_regular D i).symm.subset.trans (closure_minimal hs (upper_shape hn ho).closed)
    · right
      push Not at ht
      obtain ⟨x,hx,hx'⟩ := ht
      have hneg (z) (hz : z ∈ interior (D.part i)) : z.im ≤ 0 := by
        by_contra! hpos
        obtain ⟨y,hy,hy'⟩ := hc'.intermediate_value hx hz continuous_im.continuousOn
          (show (0:ℝ) ∈ Icc x.im z.im from ⟨hx'.le,hpos.le⟩)
        exact hoff y hy hy'
      have hs : interior (D.part (p i)) ⊆ upper n := by
        intro z hz
        refine ⟨D.sub _ (interior_subset hz),?_⟩
        rw [← he] at hz
        change z ∈ interior (conjLIE.toIsometryEquiv '' D.part i) at hz
        rw [← iso_int] at hz
        obtain ⟨w,hw,rfl⟩ := hz
        exact neg_nonneg.mpr (hneg w hw)
      exact (part_regular D (p i)).symm.subset.trans (closure_minimal hs (upper_shape hn ho).closed)
  obtain ⟨i,hi⟩ : ∃ i, A i := (hs 0).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have h (j) : j = i ∨ p j = i := (hs j).imp (fun a => hu a hi) (fun a => hu a hi)
  have h' (j k) (hne : j ≠ k) : i = j ∨ i = k := by
    rcases h j with hh|hh
    · exact Or.inl hh.symm
    rcases h k with he'|he'
    · exact Or.inr he'.symm
    exact (hne (hinj (hh.trans he'.symm))).elim
  have := h' 0 1 (by decide)
  have := h' 0 2 (by decide)
  have := h' 1 2 (by decide)
  omega

/-- If an involutive symmetry of the polygon exchanges the four parts
in pairs, their common prototype must have disconnected interior. -/
theorem mirror_prototype (D : Dissection n 4) (hn : 3 ≤ n) (ho : Odd n)
    (hg : g '' frame n 1 = frame n 1) (hi : Function.Involutive g)
    (hp : ∀ i, ∃ j, i ≠ j ∧ g '' D.part i = D.part j) :
    ¬ IsPreconnected (interior D.P) := by
  have hne : g ≠ 1 := by
    intro e
    obtain ⟨j,hj,he⟩ := hp 0
    rw [e] at he
    exact hj (part_injective D ((image_id _).symm.trans he))
  obtain ⟨u,hu,h⟩ := reflection_chart hn ho hg hi hne
  have hcomm (x : ℂ) : conj (u.symm x) = u.symm (g x) := by
    apply u.injective
    rw [← h, IsometryEquiv.apply_symm_apply,IsometryEquiv.apply_symm_apply]
  apply conjugate_pair (transport D u hu) hn ho
  intro i
  obtain ⟨j,hj,hg'⟩ := hp i
  have he (k) : (transport D u hu).part k = u.symm '' D.part k :=
    (image_image u.symm (D.f k) D.P).symm
  refine ⟨j,hj,?_⟩
  rw [he,he,← hg',image_image,image_image]
  exact congrArg (fun f => f '' D.part i) (funext hcomm)

/-- Every individual part has disconnected interior as well. -/
theorem mirror_disconnected (D : Dissection n 4) (hn : 3 ≤ n) (ho : Odd n)
    (hg : g '' frame n 1 = frame n 1) (hi : Function.Involutive g)
    (hp : ∀ i, ∃ j, i ≠ j ∧ g '' D.part i = D.part j) (i : Fin 4) :
    ¬ IsConnected (interior (D.part i)) := by
  intro hc
  apply mirror_prototype D hn ho hg hi hp
  have he := hc.isPreconnected.image (D.f i).symm (D.f i).symm.continuous.continuousOn
  rw [iso_int,Dissection.part] at he
  simpa [image_image] using he

end Poly.HalfOdd
