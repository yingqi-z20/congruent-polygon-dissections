module

public import Existence.Nine.CenterTest

/-! The two central words and their dihedral images. The first word changes
layers without moving, the second produces the small generating step. -/

@[expose] public section
namespace Existence.Nine
open Descent DihedralGroup

namespace Center
set_option maxRecDepth 4096

theorem switch {x : ℂ} (hx : ‖x‖ ≤ 3/20) : Route 0 x 1 x 3 := by
  have h0 : x + pt Z6.zero = x := by simp [pt]
  have h := checked (d := Z6.zero) (f := Z6.zero) (s := 0) (t := 1)
    (r := [(0,13,7),(1,15,5),(3,16,4)]) (by decide +kernel) hx (by rw [h0]; exact ball_P hx)
  rw [h0,Nat.cast_zero,Nat.cast_one] at h
  exact h

theorem shift {x : ℂ} (hx : ‖x‖ ≤ 3/20) : Route 0 x 2 (x + lam) 4 := by
  have h0 : x + pt Z6.zero = x := by simp [pt]
  have h := checked (d := Z6.zero) (f := lamZ) (s := 0) (t := 2)
    (r := [(0,13,7),(1,14,5),(5,9,2),(0,14,6)]) (by decide +kernel) hx
    (by rw [h0]; exact ball_P hx)
  rw [h0,Nat.cast_zero,Nat.cast_ofNat,lamZ_pt] at h
  exact h

theorem nextLayer (s : ZMod 3) {x : ℂ} (hx : ‖x‖ ≤ 3/20) : Route s x (s+1) x 3 := by
  let j := (s.val : ZMod 9)
  have hj : red j = s := by
    have ht := s.val_lt
    rw [red_apply]
    simp only [j, ZMod.val_natCast, Nat.mod_eq_of_lt (show s.val < 9 by omega),
      ZMod.natCast_zmod_val]
  have h := (switch (x := gf (r j)⁻¹ x) (by rwa [norm_gf])).map (r j)
  rw [gf_inv', smul_layer,smul_layer,layerAct,layerAct,hj,zero_add,add_comm 1] at h
  exact h

theorem changeLayer (s t : ZMod 3) {x : ℂ} (hx : ‖x‖ ≤ 3/20) :
    ∃ n, Route s x t x n ∧ n ≤ 3 := by
  have h : ∀ a b : ZMod 3, a = b ∨ b = a+1 ∨ a = b+1 := by decide
  rcases h s t with rfl|rfl|rfl
  · exact ⟨0,.refl _ _,by decide⟩
  · exact ⟨3,nextLayer s hx,le_rfl⟩
  · exact ⟨3,(nextLayer t hx).rev,le_rfl⟩

theorem move (s t : ZMod 3) {x y : ℂ} (hx : ‖x‖ ≤ 3/20) (hy : ‖y‖ ≤ 3/20)
    (j : ℕ) (he : y = x + lam * U^j) :
    ∃ n, Route s x t y n ∧ n ≤ 10 := by
  let h : H := r (j : ZMod 9)
  have hrot : gf h lam = lam * U^j := by
    rw [show h = r (j : ZMod 9) from rfl,gf,ZMod.val_natCast,U_pow_mod,mul_comm]
  have hm := (shift (x := gf h⁻¹ x) (by rwa [norm_gf])).map h
  rw [gf_add, gf_inv', hrot, ← he] at hm
  obtain ⟨n,hn,h₁⟩ := changeLayer s (h • (0 : ZMod 3)) hx
  obtain ⟨m,hp,h₂⟩ := changeLayer (h • (2 : ZMod 3)) t hy
  exact ⟨_,(hn.trans hm).trans hp,by omega⟩

end Center

theorem small_route (s t : ZMod 3) {x y : ℂ} (hx : ‖x‖ ≤ 3/20) (hy : ‖y‖ ≤ 3/20)
    (h : y = x ∨ ∃ j : ℕ, y = x + lam * U^j ∨ y = x - lam * U^j) :
    ∃ n, Route s x t y n ∧ n ≤ 20 := by
  rcases h with rfl|⟨j,hj|hj⟩
  · obtain ⟨n,hn,hb⟩ := Center.changeLayer s t hx
    exact ⟨n,hn,by omega⟩
  · obtain ⟨n,hn,hb⟩ := Center.move s t hx hy j hj
    exact ⟨n,hn,by omega⟩
  · obtain ⟨n,hn,hb⟩ := Center.move t s hy hx j (by rw [hj,sub_add_cancel])
    exact ⟨n,hn.rev,by omega⟩

end Existence.Nine
