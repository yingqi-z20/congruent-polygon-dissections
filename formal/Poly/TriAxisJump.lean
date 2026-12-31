module

public import Poly.TriAxisSeries
public import Poly.TriAxisTriangle
public import Hepta.Additive

@[expose] public section

/-! Horizontal length jumps and oblique endpoint jumps. Tagging each tip
with its height avoids generic-slice limits. Translation in the horizontal
coordinate has no effect by cancellation separately along every line. -/
noncomputable section
namespace Poly.TriAxis
open Set Hepta Complex Function AddMonoidAlgebra
open scoped ComplexConjugate

variable {ι : Type*} {P Q : Set ℂ} {d : ℂ} {A : ι → Set ℂ}

def moments (P : Set ℂ) (d : ℂ) (w : ℂ → Series) :=
  ∑ᶠ z, tip P z d • w z

def K (P : Set ℂ) (d : ℂ) := moments P d (fun z => Y z.im)
def J (P : Set ℂ) := moments P 2 (fun z => C (z.re/2) * Y z.im)
def U (P : Set ℂ) := C (1/2) * (K P left - K P right)

theorem finite_moments (hp : Region P) (hd : d ≠ 0) (w : ℂ → Series) :
    HasFiniteSupport (fun z => tip P z d • w z) := (hp.finite_tip hd).smul_left w

theorem moments_sum [Fintype ι] (ht : Tiling Q A) (hp : ∀ i, Region (A i))
    (hd : d ≠ 0) (w : ℂ → Series) : (∑ i, moments (A i) d w) = moments Q d w := by
  unfold moments
  rw [← finsum_sum_comm _ (fun z i => tip (A i) z d • w z)
    (fun i _ => finite_moments (hp i) hd w)]
  exact finsum_congr fun z => by rw [← Finset.sum_smul,sum_tip A hp ht.apart ht.cover z hd]

theorem J_sum [Fintype ι] (ht : Tiling Q A) (hp : ∀ i, Region (A i)) :
    (∑ i, J (A i)) = J Q := moments_sum ht hp two_ne_zero _

theorem U_sum [Fintype ι] (ht : Tiling Q A) (hp : ∀ i, Region (A i)) :
    (∑ i, U (A i)) = U Q := by
  unfold U K
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,moments_sum ht hp left_ne_zero,
    moments_sum ht hp right_ne_zero]

private theorem at_ends {a b : ℂ} (he : ∀ z, tip P z d = bit (z=b) - bit (z=a))
    (w : ℂ → Series) : moments P d w = w b - w a := by
  have hf (q : ℂ) : HasFiniteSupport (fun z => bit (z=q) • w z) := by
    apply (finite_singleton q).subset
    intro z hz
    exact show z = q from by_contra fun hn => hz (by simp [bit_false hn])
  have h (q : ℂ) : (∑ᶠ z, bit (z=q) • w z) = w q := by
    rw [finsum_eq_single _ q (fun _ hn => by simp [bit_false hn]),bit_true rfl,one_smul]
  simp only [moments,he,sub_smul,finsum_sub_distrib (hf b) (hf a),h]

theorem J_T : J T = 1 := by
  rw [J,at_ends tip_base]
  simp only [one_re,one_im,neg_re,neg_im,neg_zero,Y_zero,mul_one,← map_sub]
  norm_num

theorem U_T : U T = 1 - Y 1 := by
  rw [U,K,K,at_ends tip_left,at_ends tip_right]
  simp only [one_im,neg_im,neg_zero,Y_zero,I_im]
  have h : C (1/2) + C (1/2) = 1 := by rw [← map_add,add_halves,map_one]
  linear_combination (1-Y 1)*h

theorem moments_shift (t : ℂ) (P : Set ℂ) (d : ℂ) (w : ℂ → Series) :
    moments (shift t P) d w = moments P d (fun z => w (z+t)) := by
  unfold moments
  rw [← finsum_comp_equiv (Equiv.addRight t)]
  simp only [Equiv.coe_addRight,tip_shift,add_sub_cancel_right]

theorem K_shift (t : ℂ) (P : Set ℂ) (d : ℂ) :
    K (shift t P) d = Y t.im * K P d := by
  rw [K,moments_shift,K,moments,moments,mul_finsum]
  apply finsum_congr
  intro z
  rw [add_im,mul_smul_comm,Y_mul,add_comm]

theorem J_shift (hp : Region P) (t : ℂ) : J (shift t P) = Y t.im * J P := by
  let w := fun z : ℂ => C (z.re/2) * Y z.im
  have h (z : ℂ) : w (z+t) = Y t.im * w z + C (t.re/2)*Y t.im * Y z.im := by
    unfold w
    rw [add_re,add_im,add_div,map_add,← Y_mul]
    ring
  have hz : K P 2 = 0 := by
    apply tip_weighted_sum hp two_ne_zero
    intro a b he
    change (a/2).im = (b/2).im at he
    rw [div_ofNat_im,div_ofNat_im] at he
    exact congrArg Y (by linarith : a.im = b.im)
  change moments (shift t P) 2 w = _
  rw [moments_shift]
  calc
    _ = Y t.im * J P + C (t.re/2)*Y t.im * K P 2 := by
      unfold J K moments
      rw [mul_finsum,mul_finsum,← finsum_add_distrib]
      · apply finsum_congr
        intro z
        dsimp only
        rw [h,smul_add,mul_smul_comm,mul_smul_comm]
      · simp_rw [mul_smul_comm]
        exact finite_moments hp two_ne_zero _
      · simp_rw [mul_smul_comm]
        exact finite_moments hp two_ne_zero _
    _ = _ := by rw [hz,mul_zero,add_zero]

theorem U_shift (P : Set ℂ) (t : ℂ) : U (shift t P) = Y t.im * U P := by
  rw [U,K_shift,K_shift,U]
  ring

def readAt (x : ℝ) : Series →+ ℝ where
  toFun P := P.coeff x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_finsum {α : Type*} {f : α → Series} (hf : HasFiniteSupport f) (x : ℝ) :
    (∑ᶠ i, f i).coeff x = ∑ᶠ i, (f i).coeff x := map_finsum (readAt x) hf

theorem coeff_sum {α : Type*} (s : Finset α) (f : α → Series) (x : ℝ) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := map_sum (readAt x) f s

theorem J_coeff (hp : Region P) (x : ℝ) : (J P).coeff x =
    ∑ᶠ z : ℂ, if z.im = x then (tip P z 2 : ℝ)*(z.re/2) else 0 := by
  rw [J,moments,coeff_finsum (finite_moments hp two_ne_zero _)]
  apply finsum_congr
  intro z
  rw [coeff_smul_apply,coeff_C_mul,coeff_Y,zsmul_eq_mul]
  by_cases h : z.im = x <;> simp [h,Ne.symm]

theorem height_two (z : ℂ) : height 2 z = z.im/2 := div_ofNat_im z 2

/-- A nonzero horizontal jump requires at least two distinct points on
the corresponding line. This rules out an upside-down copy at the apex. -/
theorem J_pair (hp : Region P) {x : ℝ} (hx : (J P).coeff x ≠ 0) :
    ∃ z ∈ P, ∃ w ∈ P, w ≠ z ∧ z.im = x ∧ w.im = x := by
  have ht : ∃ z : ℂ, z.im = x ∧ tip P z 2 ≠ 0 := by
    by_contra! hn
    apply hx
    rw [J_coeff hp]
    apply finsum_eq_zero_of_forall_eq_zero
    intro z
    split
    · rename_i he
      simp [hn z he]
    · rfl
  obtain ⟨z,hz,ht⟩ := ht
  obtain ⟨K,hf,hk,rfl⟩ := hp
  obtain ⟨C,hC,h|h⟩ := tip_face hf hk two_ne_zero ht
  · obtain ⟨w,hw,hne,he⟩ := h.other
    rw [height_two,height_two] at he
    exact ⟨z,subset_sUnion_of_mem hC h.mem,w,subset_sUnion_of_mem hC hw,hne,hz,by linarith⟩
  · obtain ⟨w,hw,hne,he⟩ := h.other
    rw [height_neg,height_neg,height_two,height_two] at he
    exact ⟨z,subset_sUnion_of_mem hC h.mem,w,subset_sUnion_of_mem hC hw,hne,hz,by linarith⟩

end Poly.TriAxis
