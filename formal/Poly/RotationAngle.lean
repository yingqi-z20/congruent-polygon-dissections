module

public import Poly.RotationProbe
public import Poly.RotationPackets
public import Poly.Tip
public import Poly.TriAxisJump

@[expose] public section

/-! Finite signed records with a real argument for each unoriented ray.
The half-open interval [0,π) represents each antipodal pair exactly once. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex Function TriAxis
open scoped Real

variable {P : Set ℂ} {d z : ℂ} {t x : ℝ} {n k : ℕ} {w : ℝ}

theorem cis_pi : cis π = -1 := by simp [cis]
theorem cis_zero : cis 0 = 1 := by simp [cis]
theorem cis_ne (x : ℝ) : cis x ≠ 0 := norm_ne_zero_iff.mp ((cis_norm x).trans_ne one_ne_zero)

theorem cis_pi_sub (x : ℝ) : cis (π-x) = -(cis x)⁻¹ := by
  rw [cis_sub,cis_pi,neg_div,one_div]

theorem cis_add_pi (x : ℝ) : cis (x+π) = -cis x := by rw [cis_add,cis_pi,mul_neg_one]

theorem cis_inj {x y : ℝ} (hx : x ∈ Ico 0 (2*π)) (hy : y ∈ Ico 0 (2*π))
    (he : cis x = cis y) : x = y :=
  Circle.exp_injOn_Ico (by rw [sub_zero]) hx hy (Subtype.ext he)

private theorem circle_half (y : Circle) :
    ∃ x ∈ Ico (0:ℝ) π, Circle.exp x = y ∨ -Circle.exp x = y := by
  have hy (t : ℝ) : -Circle.exp t = Circle.exp (t+π) := Subtype.ext (cis_add_pi t).symm
  have he := Circle.exp_arg y
  rcases lt_or_ge (y:ℂ).arg 0 with h|h
  · refine ⟨(y:ℂ).arg+π,⟨by linarith [neg_pi_lt_arg (y:ℂ)],by linarith⟩,.inr ?_⟩
    apply Eq.trans _ he
    apply Subtype.ext
    rw [Circle.coe_neg]
    change -cis _ = cis _
    rw [cis_add_pi,neg_neg]
  rcases (arg_le_pi (y:ℂ)).eq_or_lt with hπ|hπ
  · refine ⟨0,⟨le_rfl,Real.pi_pos⟩,.inr ?_⟩
    rw [hy,zero_add,← hπ,he]
  exact ⟨_,⟨h,hπ⟩,.inl he⟩

/-- Restrict a signed endpoint to a half-open half-turn. -/
def half (P : Set ℂ) (z d : ℂ) (t : ℝ) : ℤ :=
  if t ∈ Ico (0:ℝ) π then tip P z (cis t*d) else 0

theorem half_range (h : half P z d t ≠ 0) : t ∈ Ico (0:ℝ) π := by
  by_contra he
  exact h (by rw [half,ite_eq_right he])

theorem half_finite (h : Region P) (hd : d ≠ 0) (z : ℂ) : HasFiniteSupport (half P z d) := by
  have hi : InjOn Circle.exp (support (half P z d)) :=
    (Circle.exp_injOn_Ico (by linarith [Real.pi_pos] : π-0 ≤ 2*π)).mono
      (fun _ ht => half_range ht)
  apply Set.Finite.of_finite_image _ hi
  apply (tip_finite_angle_at h hd z).subset
  rintro _ ⟨t,ht,rfl⟩
  change tip P z (cis t*d) ≠ 0
  have he := half_range ht
  simpa only [mem_support,half,ite_eq_left he] using ht

theorem half_total (h : Region P) (hd : d ≠ 0) (z : ℂ) : (∑ᶠ t, half P z d t) = 0 := by
  classical
  let S := (show (support (half P z d)).Finite from half_finite h hd z).toFinset
  have hs (x : ℝ) : x ∈ S ↔ half P z d x ≠ 0 := by simp [S,mem_support]
  let l := fun t => Circle.exp t
  let r := fun t => -Circle.exp t
  let f := fun y : Circle => tip P z ((y:ℂ)*d)
  have hf (x) (hx : x ∈ Ico (0:ℝ) π) : f (l x) = half P z d x := by
    rw [half,ite_eq_left hx]; rfl
  have hg (x) (hx : x ∈ Ico (0:ℝ) π) : f (r x) = half P z d x := by
    change tip P z (↑(-Circle.exp x)*d) = _
    rw [Circle.coe_neg,neg_mul,tip_neg]
    exact hf x hx
  have ht (x) (hx : x ∈ S) := half_range ((hs x).mp hx)
  have hsub : support f ⊆ ↑(S.image l ∪ S.image r) := by
    intro y hy
    obtain ⟨x,hx,he|he⟩ := circle_half y
    · subst y
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x,(hs x).mpr (by rw [← hf x hx]; exact hy),rfl⟩)
    subst y
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨x,(hs x).mpr (by rw [← hg x hx]; exact hy),rfl⟩)
  have hi : InjOn l ↑S :=
    (Circle.exp_injOn_Ico (by linarith [Real.pi_pos] : π-0 ≤ 2*π)).mono (fun x hx => ht x hx)
  have hj : InjOn r ↑S := fun x hx y hy e => hi hx hy (neg_injective e)
  have hdis : Disjoint (S.image l) (S.image r) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t,ht',he⟩ := Finset.mem_image.mp hy'
    have h₁ := ht x hx
    have h₂ := ht t ht'
    have he' : cis (t+π) = cis x := by
      rw [cis_add_pi]
      exact congrArg (fun a : Circle => (a:ℂ)) he
    have he'' := cis_inj ⟨by linarith [h₂.1,Real.pi_pos],by linarith [h₂.2]⟩
      ⟨h₁.1,by linarith [h₁.2,Real.pi_pos]⟩ he'
    linarith [h₁.2,h₂.1]
  have hsum : ∑ᶠ y, f y = 0 := tip_angular h hd z
  rw [finsum_eq_sum_of_support_subset _ hsub,Finset.sum_union hdis,Finset.sum_image hi,
    Finset.sum_image hj,Finset.sum_congr rfl (fun x hx => hf x (ht x hx)),
    Finset.sum_congr rfl (fun x hx => hg x (ht x hx))] at hsum
  rw [finsum_eq_sum_of_support_subset _ (show support (half P z d) ⊆ ↑S from fun x => (hs x).mpr)]
  exact (add_self_eq_zero.mp hsum)

def rays (P : Set ℂ) (z d : ℂ) (t : ℝ) : ℤ :=
  if t ∈ Ioo (0:ℝ) π then tip P z (cis t*d) else 0

theorem rays_finite (h : Region P) (hd : d ≠ 0) (z : ℂ) : HasFiniteSupport (rays P z d) := by
  apply (half_finite h hd z).subset
  intro t ht
  by_cases hm : t ∈ Ioo (0:ℝ) π
  · change half P z d t ≠ 0
    have hm' := Ioo_subset_Ico_self hm
    rw [half,ite_eq_left hm']
    simpa only [mem_support,rays,ite_eq_left hm] using ht
  exact (ht (by rw [rays,ite_eq_right hm])).elim

def series (f : ℝ → ℤ) := ∑ᶠ t, f t • Y t

private theorem series_finite {f : ℝ → ℤ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun t => f t • Y t) := by
  apply hf.subset
  intro t ht h0
  exact ht (by simp [h0])

theorem series_coeff {f : ℝ → ℤ} (hf : HasFiniteSupport f) (x : ℝ) :
    (series f).coeff x = f x := by
  rw [series,coeff_finsum (series_finite hf),
    finsum_eq_single _ x (fun t ht => by
      rw [AddMonoidAlgebra.coeff_smul_apply,coeff_Y,ite_eq_right (Ne.symm ht),smul_zero])]
  rw [AddMonoidAlgebra.coeff_smul_apply,coeff_Y,ite_eq_left rfl,zsmul_eq_mul,mul_one]

theorem series_mass {f : ℝ → ℤ} (hf : HasFiniteSupport f) :
    mass (series f) = ((∑ᶠ t, f t : ℤ) : ℝ) := by
  rw [series,map_finsum _ (series_finite hf)]
  have he := map_finsum (Int.castAddHom ℝ) hf
  simpa [map_zsmul] using he.symm

/-- Angular endpoint jumps strictly inside a half-turn, together with
the signed horizontal jump omitted from the angular record. -/
def record (P : Set ℂ) (z d : ℂ) : Series × ℤ := (series (rays P z d), -tip P z d)

theorem rec_zero (h : Region P) (hd : d ≠ 0) (hz : z ∉ P) : record P z d = 0 := by
  have h0 (u) : tip P z u = 0 := by_contra fun hn => hz (tip_mem h.closed hn)
  apply Prod.ext
  · apply series_ext
    intro t
    change (series (rays P z d)).coeff t = 0
    rw [series_coeff (rays_finite h hd z)]
    simp [rays,h0]
  exact neg_eq_zero.mpr (h0 d)

theorem unitRegion (hn : 3 ≤ n) : Region (frame n 1) := by
  refine ⟨{frame n 1},finite_singleton _,?_,(sUnion_singleton _).symm⟩
  rintro _ (rfl : _ = _)
  exact ⟨⟨_,crown_finite (by omega : 0 < n),rfl⟩,(unitBody hn).thick⟩

theorem sum_records (D : Dissection n k) (hn : 3 ≤ n) (hw : 0 < w) (c z : ℂ)
    (hd : d ≠ 0) :
    (∑ i, record (block D c w i) ((z-D.f i c)/(w:ℂ)) d) = record (frame n 1) z d := by
  have hreg : Region (frame n 1) := unitRegion hn
  apply Prod.ext
  · simp only [Prod.fst_sum,record]
    apply series_ext
    intro t
    rw [TriAxis.coeff_sum,series_coeff (rays_finite hreg hd _)]
    have hreg' (i) : Region (block D c w i) := view_region hw (D.region i) _
    simp_rw [series_coeff (rays_finite (hreg' _) hd _)]
    by_cases ht : t ∈ Ioo (0:ℝ) π
    · simp only [rays,ite_eq_left ht]
      exact_mod_cast sum_tips D hn hw c z (mul_ne_zero (cis_ne t) hd)
    simp [rays,ht]
  simp only [Prod.snd_sum,record,Finset.sum_neg_distrib,sum_tips D hn hw c z hd]

end Poly.Rotation
