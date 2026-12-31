module

public import Poly.SignedMotions

@[expose] public section

/-! The signed parallelogram is bilinear over the integers using
translations alone. The half-turn identity is a separate step. -/

noncomputable section
namespace Poly.Signed
open Hepta Complex Winding

variable {Γ : AddSubgroup ℂ} {R : AddSubgroup Fn} {u v w : ℂ} {n : ℕ}

@[simp] theorem B_zero_left (R : AddSubgroup Fn) (x : ℂ) : B R 0 x = 0 := by
  rw [B_edges,zero_add,E_self,E_self,E_swap R 0 x]
  abel

@[simp] theorem B_zero_right (R : AddSubgroup Fn) (x : ℂ) : B R x 0 = 0 := by
  rw [B_swap,B_zero_left,neg_zero]

theorem cocycle (ht : translations Γ ≤ R) (hu : u ∈ Γ) (v w : ℂ) :
    T R u v + T R (u+v) w = T R v w + T R u (v+w) := by
  have he := A_translate ht hu 0 v (v+w)
  rw [zero_add,add_comm v u,add_comm (v+w) u] at he
  unfold T
  rw [four,add_assoc u v w,he,add_comm]

theorem B_add_left (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hw : w ∈ Γ) (v : ℂ) :
    B R (u+v) w = B R u w + B R v w := by
  have h₁ := eq_sub_of_add_eq' (cocycle ht hu v w)
  have h₂ := eq_sub_of_add_eq' (cocycle ht hw u v).symm
  have h₃ := eq_sub_of_add_eq' (cocycle ht hu w v)
  rw [add_comm w u] at h₂
  rw [add_comm w v] at h₃
  rw [B,B,B,h₁,h₂,h₃]
  abel

theorem B_add_right (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) (w : ℂ) :
    B R u (v+w) = B R u v + B R u w := by
  rw [B_swap R (v+w) u,B_add_left ht hv hu,B_swap R v u,B_swap R w u]
  abel

theorem B_neg_left (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) :
    B R (-u) v = -B R u v := by
  have h := B_add_left ht hu hv (-u)
  rw [add_neg_cancel,B_zero_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem B_neg_right (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) :
    B R u (-v) = -B R u v := by
  rw [B_swap R (-v) u,B_neg_left ht hv hu,B_swap R u v,neg_neg]

theorem B_sub_left (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) (hw : w ∈ Γ) :
    B R (u-v) w = B R u w - B R v w := by
  rw [sub_eq_add_neg,B_add_left ht hu hw,B_neg_left ht hv hw,sub_eq_add_neg]

theorem B_sub_right (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) (hw : w ∈ Γ) :
    B R u (v-w) = B R u v - B R u w := by
  rw [sub_eq_add_neg,B_add_right ht hu hv,B_neg_right ht hu hw,sub_eq_add_neg]

theorem B_nsmul_left (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) (j : ℕ) :
    B R (j • u) v = j • B R u v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul,B_add_left ht (Γ.nsmul_mem hu j) hv,ih,succ_nsmul]

theorem B_nsmul_right (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) (j : ℕ) :
    B R u (j • v) = j • B R u v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul,B_add_right ht hu (Γ.nsmul_mem hv j),ih,succ_nsmul]

theorem B_zsmul_left (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) (j : ℤ) :
    B R (j • u) v = j • B R u v := by
  cases j with
  | ofNat j => simpa only [Int.ofNat_eq_natCast,natCast_zsmul] using B_nsmul_left ht hu hv j
  | negSucc j =>
    rw [negSucc_zsmul,negSucc_zsmul,B_neg_left ht (Γ.nsmul_mem hu _) hv,B_nsmul_left ht hu hv]

theorem B_zsmul_right (ht : translations Γ ≤ R) (hu : u ∈ Γ) (hv : v ∈ Γ) (j : ℤ) :
    B R u (j • v) = j • B R u v := by
  rw [B_swap R (j • v) u,B_zsmul_left ht hv hu,B_swap R u v,zsmul_neg,neg_neg]

theorem B_two_T (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n) (hu : u ∈ Γ) (hv : v ∈ Γ) :
    B R u v = (2:ℕ) • T R u v := by
  have h := A_half hm hn he (Γ.add_mem hu hv) 0 u (u+v)
  rw [sub_zero,add_sub_cancel_left,sub_self,add_comm u v,A_reverse] at h
  have h' : -T R v u = T R u v := by simpa only [T,add_comm u v] using h
  rw [B,sub_eq_add_neg,h',two_smul]

theorem B_two_A (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n) (hu : u ∈ Γ) (hv : v ∈ Γ) :
    B R u v = (2:ℕ) • A R 0 u v := by
  have h := B_two_T hm hn he hu (Γ.sub_mem hv hu)
  rwa [B_sub_right (moves_trans hm) hu hv hu,B_self,sub_zero,T,add_sub_cancel] at h

end Poly.Signed
