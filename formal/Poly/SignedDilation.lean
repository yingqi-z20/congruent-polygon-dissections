module

public import Poly.SignedBilinear

@[expose] public section

/-! Integer dilations. Splitting a large triangle leaves two smaller
ones and a parallelogram. Only the two translations used to move
the smaller triangles must lie in the lattice. -/

noncomputable section
namespace Poly.Signed
open Hepta Complex Winding

variable {Γ : AddSubgroup ℂ} {R : AddSubgroup Fn} {x y : ℂ} {n : ℕ}

def dilate (R : AddSubgroup Fn) (x y : ℂ) (j : ℕ) := A R 0 (j • x) (j • y)

@[simp] theorem dilate_zero (R : AddSubgroup Fn) (x y : ℂ) : dilate R x y 0 = 0 := by
  rw [dilate,zero_smul,zero_smul]
  exact A_zero R (by simp [det])

@[simp] theorem dilate_one (R : AddSubgroup Fn) (x y : ℂ) : dilate R x y 1 = A R 0 x y := by
  simp [dilate]

private theorem cut_aux (R : AddSubgroup Fn) (x y u v : ℂ)
    (hx : det (x-0) (u-0) = 0) (hy : det (y-v) (0-v) = 0)
    (hs : det ((x+y)-u) (v-u) = 0) :
    A R 0 u v = A R y (x+y) v + A R x u (x+y) + B R x y := by
  rw [A_edges,A_edges,A_edges,B_edges,← E_add R hx,← E_add R hy,← E_add R hs,
    E_swap R (x+y) y,E_swap R x (x+y)]
  abel

theorem cut (R : AddSubgroup Fn) (x y : ℂ) (j k : ℕ) :
    dilate R x y (j+k) =
      A R (k • y) (j • x + k • y) ((j+k) • y) +
      A R (j • x) ((j+k) • x) (j • x + k • y) + B R (j • x) (k • y) := by
  apply cut_aux <;> simp [det,nsmul_eq_mul] <;> ring

theorem dilate_add (ht : translations Γ ≤ R) (x y : ℂ) (j k : ℕ)
    (hx : j • x ∈ Γ) (hy : k • y ∈ Γ) :
    dilate R x y (j+k) = dilate R x y j + dilate R x y k + B R (j • x) (k • y) := by
  have h₁ := A_translate ht hy 0 (j • x) (j • y)
  have h₂ := A_translate ht hx 0 (k • x) (k • y)
  rw [zero_add,← add_nsmul] at h₁
  rw [zero_add,add_comm (k • x),add_comm (k • y),← add_nsmul] at h₂
  rw [cut,h₁,h₂]
  rfl

/-- Square scaling for two lattice vectors requires no reflection. -/
theorem dilate_square (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hy : y ∈ Γ) (j : ℕ) :
    dilate R x y j = j^2 • A R 0 x y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [dilate_add (moves_trans hm) x y j 1 (Γ.nsmul_mem hx j) (by simpa),
      dilate_one,ih,one_smul,B_nsmul_left (moves_trans hm) hx hy,B_two_A hm hn he hx hy]
    rw [show (j+1)^2 = j^2 + 1 + 2*j by ring,add_nsmul,add_nsmul,one_nsmul,mul_nsmul]

theorem dilate_two (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hy : y ∈ Γ) :
    A R 0 ((2:ℕ) • x) ((2:ℕ) • y) = (2:ℕ) • B R x y := by
  rw [← dilate,dilate_square hm hn he hx hy,B_two_A hm hn he hx hy,pow_two,mul_nsmul]

theorem midpoint (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hy : y ∈ Γ) :
    T R ((2:ℕ) • x) ((2:ℕ) • y) = (2:ℕ) • B R x y := by
  rw [T,← nsmul_add,dilate_two hm hn he hx (Γ.add_mem hx hy),
    B_add_right (moves_trans hm) hx hx,B_self,zero_add]

end Poly.Signed
