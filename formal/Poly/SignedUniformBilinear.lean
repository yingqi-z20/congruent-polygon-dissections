module

public import Poly.SignedUniformBasic

@[expose] public section

/-! Parallelogram arithmetic carried out simultaneously for all orders.
Each invocation of translate uses one fixed pair of translation vectors. -/

noncomputable section
namespace Poly.Signed.Uniform
open Hepta Complex
open scoped ComplexConjugate

variable {Γ : AddSubgroup ℂ} {m : ℕ} {x y u v : Vec}

local instance instResult (m : ℕ) (Γ : AddSubgroup ℂ) : AddCommGroup (Result m Γ) :=
  QuotientAddGroup.Quotient.addCommGroup (subgroup m Γ)

def Tpl (m : ℕ) (Γ : AddSubgroup ℂ) (u v : Vec) := F m Γ 0 u (u+v)
def P (m : ℕ) (Γ : AddSubgroup ℂ) (u v : Vec) := Tpl m Γ u v - Tpl m Γ v u

theorem P_swap (m : ℕ) (Γ : AddSubgroup ℂ) (x y : Vec) : P m Γ y x = -P m Γ x y :=
  by rw [P,P,neg_sub]

@[simp] theorem P_self (m : ℕ) (Γ : AddSubgroup ℂ) (x : Vec) : P m Γ x x = 0 := sub_self _

theorem cocycle (m : ℕ) (hx : x ∈ Γ.prod Γ) (y z : Vec) :
    Tpl m Γ x y + Tpl m Γ (x+y) z = Tpl m Γ y z + Tpl m Γ x (y+z) := by
  have ht := translate m hx 0 y (y+z)
  rw [zero_add,add_comm y x,add_comm (y+z) x] at ht
  unfold Tpl
  rw [four_points,add_assoc x y z,ht,add_comm]

theorem P_add (m : ℕ) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) (z : Vec) :
    P m Γ (x+z) y = P m Γ x y + P m Γ z y := by
  have h₁ := eq_sub_of_add_eq' (cocycle m hx z y)
  have h₂ := eq_sub_of_add_eq' (cocycle m hy x z).symm
  have h₃ := eq_sub_of_add_eq' (cocycle m hx y z)
  rw [add_comm y x] at h₂
  rw [add_comm y z] at h₃
  rw [P,P,P,h₁,h₂,h₃]
  abel

theorem P_add' (m : ℕ) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) (z : Vec) :
    P m Γ x (y+z) = P m Γ x y + P m Γ x z := by
  rw [P_swap m Γ (y+z) x,P_add m hy hx,P_swap m Γ y x,P_swap m Γ z x]
  abel

theorem P_zero (m : ℕ) (hy : y ∈ Γ.prod Γ) : P m Γ 0 y = 0 := by
  have h := P_add m (Γ.prod Γ).zero_mem hy 0
  rw [zero_add] at h
  exact (add_right_inj _).mp (h.symm.trans (add_zero _).symm)

theorem P_neg (m : ℕ) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) :
    P m Γ (-x) y = -P m Γ x y := by
  have h := P_add m hx hy (-x)
  rw [add_neg_cancel,P_zero m hy] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem P_nsmul (m : ℕ) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) (j : ℕ) :
    P m Γ (j • x) y = j • P m Γ x y := by
  induction j with
  | zero => rw [zero_smul,zero_nsmul,P_zero m hy]
  | succ j ih => rw [succ_nsmul,P_add m ((Γ.prod Γ).nsmul_mem hx j) hy,ih,succ_nsmul]

theorem P_nsmul' (m : ℕ) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) (j : ℕ) :
    P m Γ x (j • y) = j • P m Γ x y := by
  induction j with
  | zero => rw [zero_smul,zero_nsmul,P_swap,P_zero m hx,neg_zero]
  | succ j ih => rw [succ_nsmul,P_add' m hx ((Γ.prod Γ).nsmul_mem hy j),ih,succ_nsmul]

theorem P_two (hm : 0 < m) (he : Even m) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) :
    P m Γ x y = (2:ℕ) • F m Γ 0 x y := by
  have hv := (Γ.prod Γ).sub_mem hy hx
  have h := half hm he hy 0 x y
  rw [sub_zero,sub_self,reverse] at h
  have hs := P_add' m hx hv x
  rw [sub_add_cancel,P_self,add_zero] at hs
  rw [hs,P,Tpl,Tpl,add_sub_cancel,sub_add_cancel,sub_eq_add_neg,h,two_nsmul]

private theorem F_cut (m : ℕ) (Γ : AddSubgroup ℂ) (x y : Vec) :
    F m Γ 0 (x+x) (y+y) =
      F m Γ y (x+y) (y+y) + F m Γ x (x+x) (x+y) + P m Γ x y := by
  simp only [P,Tpl,F,← map_add]
  apply congrArg (pr m Γ)
  funext i
  simp only [raw,Pi.add_apply,Pi.sub_apply,map_zero,map_add]
  simpa only [dilate,add_nsmul,one_smul,B,T,map_add,map_sub] using
    congrArg (sumRot i.val) (cut ⊥ (atOrder i.val x) (atOrder i.val y) 1 1)

theorem F_two (hm : 0 < m) (he : Even m) (hx : x ∈ Γ.prod Γ) (hy : y ∈ Γ.prod Γ) :
    F m Γ 0 (x+x) (y+y) = (2:ℕ) • P m Γ x y := by
  have h₁ := translate m hy 0 x y
  have h₂ := translate m hx 0 x y
  rw [zero_add] at h₁
  rw [zero_add,add_comm y x] at h₂
  rw [F_cut,h₁,h₂,← two_smul ℕ,← P_two hm he hx hy,two_nsmul]

theorem smul_mem {d : ℂ} (hs : Stable m Γ) (hd : d ∈ coeff m) (hx : x ∈ Γ.prod Γ) :
    d • x ∈ Γ.prod Γ := ⟨hs.mul hd hx.1,hs.mul hd hx.2⟩

theorem P_rotate (m : ℕ) (Γ : AddSubgroup ℂ) (x y : Vec) :
    P m Γ (root m • x) (root m • y) = P m Γ x y := by
  have h (a b : Vec) : Tpl m Γ (root m • a) (root m • b) = Tpl m Γ a b := by
    simpa only [Tpl,pow_one,smul_zero,smul_add] using rotate m Γ 1 0 a (a+b)
  rw [P,P,h,h]

theorem transfer (hm : 0 < m) (hs : Stable m Γ) {D : ℂ} (hD : D ∈ coeff m)
    (hu : u ∈ Γ.prod Γ) (hv : v ∈ Γ.prod Γ) :
    P m Γ (D • u) v = P m Γ u (conj D • v) := by
  induction hD using Subring.closure_induction generalizing u v with
  | mem x hx =>
    obtain rfl : x = root m := hx
    have h := P_rotate m Γ u (conj (root m) • v)
    have hq : root m * conj (root m) = 1 := by
      rw [Boards.Mesh.conj_root,mul_inv_cancel₀ (sec_root_ne _)]
    rw [← mul_smul,hq,one_smul] at h
    exact h
  | zero => rw [map_zero,zero_smul,zero_smul,P_zero m hv,P_swap m Γ 0 u,P_zero m hu,neg_zero]
  | one => simp
  | neg x hx ih =>
    rw [neg_smul,map_neg,neg_smul,P_neg m (smul_mem hs hx hu) hv,
      P_swap m Γ (-(conj x • v)) u,P_neg m (smul_mem hs (coeff_conj hm hx) hv) hu,
      P_swap m Γ u (conj x • v),neg_neg,ih hu hv]
  | add x y hx _ ih ig =>
    rw [add_smul,map_add,add_smul,P_add m (smul_mem hs hx hu) hv,
      P_add' m hu (smul_mem hs (coeff_conj hm hx) hv),ih hu hv,ig hu hv]
  | mul x y hx hy ih ig =>
    rw [mul_smul,ih (smul_mem hs hy hu) hv,ig hu (smul_mem hs (coeff_conj hm hx) hv),
      map_mul,mul_comm (conj x) (conj y),mul_smul]

end Poly.Signed.Uniform
