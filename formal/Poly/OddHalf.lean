module

public import Poly.OddHalfPlacement
public import Poly.Tiling

@[expose] public section

/-! The dissection of a regular 2d-gon into 3d congruent parts for odd d ≥ 3.
The proof partitions each sector in coordinates based on its even spoke
first, then identifies every cell with an image of one of the four parts.
The counts on the two sides coincide, so the identification is bijective. -/

noncomputable section
namespace Poly
open Hepta Set Complex

namespace OddHalf
variable {d : ℕ}

private theorem inner_or_outer {k : Fin 3} (hk : k ≠ 1) :
    block (k,true) = halfLayer k.val := by
  ext ⟨x,y⟩
  simp [block, offset, hk, halfLayer]
  constructor
  · rintro ⟨_,hy,hl,hu,hd⟩
    exact ⟨hy,by linarith,hl,hu⟩
  · rintro ⟨hy,hd,hl,hu⟩
    exact ⟨by linarith,hy,hl,hu,by linarith⟩

private theorem inner_or_outer_swap {k : Fin 3} (hk : k ≠ 1) :
    block (k,false) = Prod.swap '' halfLayer k.val := by
  ext ⟨x,y⟩
  rw [mem_image]
  constructor
  · intro h
    simp [block, offset, hk] at h
    refine ⟨(y,x),?_,rfl⟩
    simp only [halfLayer,mem_ofPred_eq]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨⟨u,v⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ : v = x ∧ u = y := Prod.mk.inj e
    simp [block,offset,hk,halfLayer] at h ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Inner triangle shifted outward by 1/3 along the even spoke. -/
private theorem middle_left :
    block (1,true) = (fun p => (p.1+1/3,p.2)) '' halfLayer 0 := by
  ext ⟨x,y⟩
  rw [mem_image]
  constructor
  · intro h
    norm_num [block,offset] at h
    refine ⟨(x-1/3,y),?_,by simp⟩
    simp only [halfLayer,mem_ofPred_eq]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨⟨u,v⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ : u+1/3 = x ∧ v = y := Prod.mk.inj e
    norm_num [block,offset,halfLayer] at h ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Outer trapezoid shifted inward by 1/3 along the odd spoke. -/
private theorem middle_right :
    block (1,false) = (fun p => (p.2,p.1-1/3)) '' halfLayer 2 := by
  ext ⟨x,y⟩
  rw [mem_image]
  constructor
  · intro h
    norm_num [block,offset] at h
    refine ⟨(y+1/3,x),?_,by simp⟩
    simp only [halfLayer,mem_ofPred_eq]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨⟨u,v⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ : v = x ∧ u-1/3 = y := Prod.mk.inj e
    norm_num [block,offset,halfLayer] at h ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

def coords (A B : ℂ) (p : ℝ × ℝ) : ℂ := (p.1 : ℂ)*A + (p.2 : ℂ)*B

private theorem chart_to_coords {n : ℕ} {A B : ℂ} {b : Bool} (h : A*side n b = B)
    (p : ℝ × ℝ) : A*chart n b p = coords A B p := by
  rw [chart, coords, ← h]
  ring

abbrev Source (d : ℕ) := Move d × (Bool × Bool)
def placed (j : Source d) := place j.1 '' part (2*d) j.2

/-- The six cells listed in the sector diagram, each with a source. -/
private theorem hit (A B : ℂ) (u v : Bool) (hu : A*side (2*d) u = B)
    (hv : B*side (2*d) v = A) (i j : Fin d) (hi : spoke i = A) (hj : spoke j = -B)
    (s : Slot) : ∃ r : Source d, placed r = coords A B '' block s := by
  have h₀ : block (0,true) = halfLayer 0 := by
    simpa using inner_or_outer (k := 0) (by decide)
  have h₀' : block (0,false) = Prod.swap '' halfLayer 0 := by
    simpa using inner_or_outer_swap (k := 0) (by decide)
  have h₂ : block (2,true) = halfLayer 2 := by
    norm_num [inner_or_outer (k := 2) (by decide)]
  have h₂' : block (2,false) = Prod.swap '' halfLayer 2 := by
    norm_num [inner_or_outer_swap (k := 2) (by decide)]
  rcases s with ⟨k,b⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl|rfl|rfl <;> cases b
  · refine ⟨((1,j),true,v),?_⟩
    simp only [placed,part,ite_true,h₀',image_image]
    apply image_congr
    intro p _
    rw [place_odd,hj,neg_mul_neg,chart_to_coords hv]
    simp [coords, add_comm]
  · refine ⟨((0,i),true,u),?_⟩
    simp only [placed,part,ite_true,h₀,image_image]
    apply image_congr
    intro p _
    rw [place_even,hi,chart_to_coords hu]
  · refine ⟨((2,j),false,v),?_⟩
    simp only [placed,part,Bool.false_eq_true,ite_false,middle_right,image_image]
    apply image_congr
    intro p _
    rw [place_slide,hj,neg_mul,mul_add,mul_neg,chart_to_coords hv]
    simp only [coords,ofReal_sub,ofReal_div,ofReal_one,ofReal_ofNat]
    ring
  · refine ⟨((2,i),true,u),?_⟩
    simp only [placed,part,ite_true,middle_left,image_image]
    apply image_congr
    intro p _
    rw [place_slide,hi,mul_add,chart_to_coords hu]
    simp only [coords,ofReal_add,ofReal_div,ofReal_one,ofReal_ofNat]
    ring
  · refine ⟨((0,j),false,v),?_⟩
    simp only [placed,part,Bool.false_eq_true,ite_false,h₂',image_image]
    apply image_congr
    intro p _
    rw [place_even,hj,neg_mul_neg,chart_to_coords hv]
    simp [coords, add_comm]
  · refine ⟨((1,i),false,u),?_⟩
    simp only [placed,part,Bool.false_eq_true,ite_false,h₂,image_image]
    apply image_congr
    intro p _
    rw [place_odd,hi,neg_neg,chart_to_coords hu]

private theorem spoke_of_pow (hd : 3 ≤ d) {z : ℂ} (h : z^d = 1) :
    ∃ i : Fin d, spoke i = z := by
  let : NeZero d := ⟨by omega⟩
  have h₁ : 0 < 2*d := by omega
  have h₂ : IsPrimitiveRoot (root (2*d)^2) d := (root_primitive h₁).pow h₁ rfl
  obtain ⟨j,hj,he⟩ := h₂.eq_pow_of_pow_eq_one h
  exact ⟨⟨j,hj⟩,he⟩

private theorem local_tiling (A B : ℂ) (e : (ℝ × ℝ) ≃ₜ ℂ) (S : Set ℂ)
    (he : ∀ p, e p = coords A B p) (hS : e '' simplex = S) :
    Tiling S (fun s => coords A B '' block s) := by
  have h : (e : (ℝ × ℝ) → ℂ) = coords A B := funext he
  rw [← h]
  constructor
  · rw [← image_iUnion, block_cover, hS]
  · intro a b hab
    rw [← e.image_interior, ← e.image_interior, disjoint_image_iff e.injective]
    exact block_apart hab

/-- Label the even endpoint A and odd endpoint B. Since d is odd, -B
is an even endpoint too. The two directions give the two coordinate
orders, and both orders map the same reference simplex onto the sector. -/
private theorem sector_split (hd : 3 ≤ d) (ho : Odd d) (l : Fin (2*d)) :
    ∃ F : Slot → Set ℂ, Tiling (sec (2*d) l) F ∧ ∀ s, ∃ r : Source d, placed r = F s := by
  have hn : 3 ≤ 2*d := by omega
  have hn' : 0 < 2*d := by omega
  have hr : root (2*d) ^ d = -1 :=
    ((root_primitive hn').pow hn' (show 2*d = d*2 from mul_comm _ _)).eq_neg_one_of_two_right
  let A := root (2*d) ^ l.val
  let B := A * root (2*d)
  have hab : A*side (2*d) true = B := rfl
  have hba : B*side (2*d) false = A := mul_inv_cancel_right₀ (sec_root_ne _) _
  have ha : (A ^ d)^2 = 1 := by
    rw [← pow_mul, mul_comm d 2]
    exact root_pow_n hn' _
  have hb : B^d = -(A^d) := by rw [show B = A*root (2*d) from rfl, mul_pow, hr, mul_neg_one]
  let e := (secEquiv hn l).toHomeomorph
  have he (p : ℝ × ℝ) : e p = coords A B p := by
    change secEquiv hn l p = _
    rw [secEquiv_apply,coords]
    dsimp [A,B]
    ring
  have hs : e '' simplex = sec (2*d) l := sec_image hn l
  rcases sq_eq_one_iff.mp ha with ha|ha
  · obtain ⟨i,hi⟩ := spoke_of_pow hd ha
    obtain ⟨j,hj⟩ := spoke_of_pow hd (show (-B)^d = 1 by rw [ho.neg_pow,hb,neg_neg,ha])
    exact ⟨_,local_tiling A B e _ he hs,hit A B true false hab hba i j hi hj⟩
  · obtain ⟨i,hi⟩ := spoke_of_pow hd (show B^d = 1 by rw [hb,ha,neg_neg])
    obtain ⟨j,hj⟩ := spoke_of_pow hd (show (-A)^d = 1 by rw [ho.neg_pow,ha,neg_neg])
    let e' := (Homeomorph.prodComm ℝ ℝ).trans e
    have he' (p : ℝ × ℝ) : e' p = coords B A p := by
      change e p.swap = _
      rw [he]
      simp [coords,add_comm]
    have hs' : e' '' simplex = sec (2*d) l := by
      have hswap : Prod.swap '' simplex = simplex := by
        ext ⟨x,y⟩
        constructor
        · rintro ⟨⟨u,v⟩,⟨hu,hv,h⟩,eq⟩
          obtain ⟨rfl,rfl⟩ : v = x ∧ u = y := Prod.mk.inj eq
          exact ⟨hv,hu,by dsimp only at h ⊢; rwa [add_comm]⟩
        · rintro ⟨hx,hy,h⟩
          exact ⟨(y,x),⟨hy,hx,by dsimp only at h ⊢; rwa [add_comm]⟩,rfl⟩
      change (fun p : ℝ × ℝ => e p.swap) '' simplex = _
      rw [← image_image,hswap,hs]
    exact ⟨_,local_tiling B A e' _ he' hs',hit B A false true hba hab i j hi hj⟩

theorem cells_tile (hd : 3 ≤ d) (ho : Odd d) : Tiling (frame (2*d) 1) (@placed d) := by
  have hn : 3 ≤ 2*d := by omega
  choose F hF using sector_split hd ho
  have hi := (sector_tiling hn).bind (B := F) (fun i => (hF i).1)
  apply hi.relabel
  · rintro ⟨i,s⟩
    obtain ⟨r,hr⟩ := (hF i).2 s
    dsimp only
    rw [← hr,placed,← iso_int]
    exact (part_cell hn r.2).thick.image _
  · exact fun ⟨i,s⟩ => (hF i).2 s
  · simp [Source,Move,Slot]
    ring

theorem prototype_tiling (hd : 3 ≤ d) (ho : Odd d) :
    Tiling (frame (2*d) 1) (fun j : Move d => place j '' prototype (2*d)) := by
  have hn : 3 ≤ 2*d := by omega
  simp_rw [prototype, image_iUnion]
  exact Tiling.group (B := fun i j => place i '' part (2*d) j) (cells_tile hd ho)
    (fun i j => ((region_cell (part_cell hn j)).image (place i)).closed)

/-- An explicit witness, including the placement of the whole (possibly
disconnected) prototype at each index. -/
def dissection (hd : 3 ≤ d) (ho : Odd d) : Dissection (2*d) (3*d) where
  P := prototype (2*d)
  f i := place (finProdFinEquiv.symm i)
  shape := region_iUnion (fun j => region_cell (part_cell (by omega) j))
  thick := (part_cell (n := 2*d) (by omega) (true,true)).thick.mono
    (interior_mono (subset_iUnion (part (2*d)) _))
  cover := ((prototype_tiling hd ho).reindex finProdFinEquiv.symm).cover
  apart := ((prototype_tiling hd ho).reindex finProdFinEquiv.symm).apart

end OddHalf

/-- When d is odd, only rotations and translations are needed. -/
theorem odd_half_direct {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    ∃ D : Dissection (2*d) (3*d), ∀ i, ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, D.f i z = a*z+b :=
  ⟨OddHalf.dissection hd ho, fun i => OddHalf.place_direct (finProdFinEquiv.symm i)⟩

theorem odd_half {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) : Splits (2*d) (3*d) :=
  ⟨OddHalf.dissection hd ho⟩

end Poly
