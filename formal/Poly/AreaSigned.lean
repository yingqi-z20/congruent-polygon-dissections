module

public import Poly.AreaParameters
public import Poly.DiameterTable

@[expose] public section

/-! The aligned group D_(2n) admits an extra factor of two. Opposite
copies are separated by testing the first moment of a single edge. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Common Diam
open scoped ComplexConjugate

variable {n k : ℕ} {D : Dissection n k} {V : Set ℂ → ℂ} {L : Shifts n}

def Aligned (D : Dissection n k) : Prop :=
  ∀ i, (linear (D.f i) 1)^(2*n) = 1

open Classical in
def negative (D : Dissection n k) (i : Fin k) : Bool :=
  if (linear (D.f i) 1)^n = 1 then false else true

def mix (D : Dissection n k) (x y : ℂ) : ℂ := ∑ i, if negative D i then y else x

def signedOrbit (D : Dissection n k) : Chain (Bool × Fin n) where
  part a := sym n a '' D.P
  weight _ := 1
  region a := D.shape.image (sym n a)

theorem signed_sum (D : Dissection n k) (V : Set ℂ → ℂ) :
    (signedOrbit D).value V = avg n V D.P := by
  simp [Chain.value,signedOrbit,avg]

theorem signed_symmetric (D : Dissection n k) (hn : 0 < n) :
    (signedOrbit D).Symmetric n := by
  intro u hu d _ w
  rw [signed_sum,signed_sum]
  let g := (rotation u).toIsometryEquiv
  have hg₀ : g 0 = 0 := mul_zero (u:ℂ)
  have hg₁ : g 1 ∈ crown n 1 := by
    change ((u:ℂ)*1)^n = 1^n
    rw [mul_one,hu,one_pow]
  obtain ⟨e,he⟩ := sym_perm hn g hg₀
    (crown_motion hn g hg₀ (show (1:ℂ) ∈ crown n 1 from rfl) hg₁)
  apply Fintype.sum_equiv e
  intro a
  change ev d w (turn u (sym n a '' D.P)) = ev d w (sym n (e a) '' D.P)
  rw [he,turn,image_image]
  rfl

theorem mix_same (D : Dissection n k) (x : ℂ) : mix D x x = k*x := by
  simp [mix,nsmul_eq_mul]

theorem mix_opposite (D : Dissection n k) (x : ℂ) :
    mix D x (-x) = mix D 1 (-1)*x := by
  rw [mix,mix,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem mix_add (D : Dissection n k) (x y : ℂ) :
    mix D x y + mix D y x = k*(x+y) := by
  rw [← mix_same D,mix,mix,mix,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [add_comm]

namespace Aligned
variable (H : Aligned D)
include H

theorem piece (ho : Odd n) (i : Fin k) :
    ∃ a, D.part i = shift (D.f i 0) (sym n a '' signed (negative D i) D.P) := by
  let g := linear (D.f i)
  have hg : g 0 = 0 := linear_zero _
  have h1 : (g 1)^n = 1 ∨ (-(g 1))^n = 1 := (odd_angular_roots ho _).mpr (H i)
  have he : D.part i = shift (D.f i 0) (g '' D.P) := by
    rw [Dissection.part,shift,image_image]
    exact congrArg (fun f : ℂ → ℂ => f '' D.P) (funext (split_iso (D.f i)))
  rw [he]
  by_cases h : (g 1)^n = 1
  · have hx : g 1 ∈ crown n 1 := h.trans (one_pow _).symm
    obtain ⟨a,ha⟩ := sym_exists ho.pos g hg
      (crown_motion ho.pos g hg (show (1:ℂ) ∈ crown n 1 from rfl) hx)
    exact ⟨a,by rw [ha,negative,ite_eq_left h]; rfl⟩
  · let f := (IsometryEquiv.neg ℂ).trans g
    have hf : f 0 = 0 := by change g (-0) = 0; rwa [neg_zero]
    have hx : f 1 ∈ crown n 1 := by
      change (g (-1))^n = 1^n
      have hn : g (-1) = -g 1 := by
        rw [← add_eq_zero_iff_eq_neg,← centered_add hg,neg_add_cancel,hg]
      rw [hn,one_pow,h1.resolve_left h]
    obtain ⟨a,ha⟩ := sym_exists ho.pos f hf
      (crown_motion ho.pos f hf (show (1:ℂ) ∈ crown n 1 from rfl) hx)
    refine ⟨a,?_⟩
    rw [ha,negative,ite_eq_right h,signed,ite_eq_left rfl,opposite,image_image]
    have he' (x : ℂ) : f (-x) = g x := by change g (- -x) = _; rw [neg_neg]
    simp only [he']

theorem value (ho : Odd n) (V : Set ℂ → ℂ)
    (hadd : ∀ {A : Fin k → Set ℂ} {T}, Tiling T A → (∀ i, Region (A i)) →
      (∑ i, V (A i)) = V T)
    (hshift : ∀ {P}, Region P → ∀ a : Bool × Fin n, ∀ i,
      V (shift (sym n a (D.f i 0)) P) = V P) :
    mix D (avg n V D.P) (avg n V (opposite D.P)) = (2*n:ℂ)*V (frame n 1) := by
  have hpiece (i) : avg n V (D.part i) =
      if negative D i then avg n V (opposite D.P) else avg n V D.P := by
    obtain ⟨a,he⟩ := H.piece ho i
    have hp : Region (signed (negative D i) D.P) := by
      unfold signed
      split
      · exact region_opp D.shape
      · exact D.shape
    have hs : avg n V (D.part i) = avg n V (sym n a '' signed (negative D i) D.P) := by
      rw [he]
      apply Finset.sum_congr rfl
      intro b _
      have h (P : Set ℂ) : sym n b '' shift (D.f i 0) P =
          shift (sym n b (D.f i 0)) (sym n b '' P) := by simp only [shift,image_image,sym_add]
      rw [h,hshift ((hp.image _).image _) b i]
    rw [hs,avg_motion ho.pos,signed]
    split <;> rfl
  have houter (a : Bool × Fin n) :
      (∑ i, V (sym n a '' D.part i)) = V (frame n 1) := by
    rw [hadd (D.tiling.image (sym n a)) (fun i => (D.region i).image _),sym_frame ho.pos]
  unfold mix
  simp_rw [← hpiece]
  unfold avg
  rw [Finset.sum_comm]
  simp [houter,nsmul_eq_mul]

theorem unbalanced (hn : 5 ≤ n) (ho : Odd n) : mix D 1 (-1) ≠ 0 := by
  have hr : root n - 1 ≠ 0 := sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega))
  have hm {P : Set ℂ} (hp : Region P) (t : ℂ) :
      ev (root n-1) id (shift t P) = ev (root n-1) id P := by
    rw [ev_shift,← sub_eq_zero,← ev_sub hp hr]
    apply tip_weighted_sum hp hr
    intro a b _
    simp
  have h := H.value ho (ev (root n-1) id) (fun h p => ev_add hr id h p)
    (fun hp _ _ => hm hp _)
  have hb : Body (frame n 1) := frame_body ho.pos (frame_thick D) 1
  rw [moment_frame hn ho hb,← avg_opp] at h
  have he : avg n (fun T => ev (root n-1) id (opposite T)) D.P =
      -avg n (ev (root n-1) id) D.P := by simp [avg,moment_opp]
  rw [he,mix_opposite] at h
  intro e
  rw [e,zero_mul] at h
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr ho.pos.ne')) hr h.symm

end Aligned
end Poly.Area
