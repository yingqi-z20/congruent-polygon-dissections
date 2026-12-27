/- Adapted from dtq1997/polygon-dissection, RegThree/Partner.lean
   revision cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0.
   Modified for Hepta. See ../NOTICE and ../LICENSE. -/
module

public import Hepta.Exterior
public import Hepta.Additive

@[expose] public section

noncomputable section
/-! Both orientation classes. The signs act on frames, not on coefficients. -/
namespace Hepta
open Set Complex Function
open scoped ComplexConjugate

abbrev View := Bool × Circle

def view (v : View) (P : Set ℂ) := turn v.2 (reflect v.1 P)

def vect (v : View) (t : ℂ) := (v.2:ℂ) * (if v.1 then conj t else t)

def follow (b : Bool) (x : Circle) : Equiv.Perm View := Equiv.prodShear
  (if b then Equiv.swap false true else Equiv.refl _)
  (fun c => Equiv.mulRight (if c then x⁻¹ else x))

variable {P Q R T : Set ℂ} {n : ℕ}

theorem view_step (v : View) (b : Bool) (x : Circle) (t : ℂ) (P : Set ℂ) :
    view v (shift t (turn x (reflect b P))) = shift (vect v t) (view (follow b x v) P) := by
  obtain ⟨c,y⟩ := v
  cases c <;> cases b <;> simp [view,reflect,follow,vect,Equiv.prodShear,turn_shift,flip_shift,flip_turn]

theorem Region.viewed (hp : Region P) (v : View) : Region (view v P) := by
  obtain ⟨_|_,y⟩ := v
  · exact hp.turned y
  · exact hp.flipped.turned y

theorem Region.finite_views (hp : Region P) {d : ℂ} (hd : d ≠ 0) :
    HasFiniteSupport (fun v => tips (view v P) d) := by
  apply (finite_univ.prod ((hp.finite_angles hd).union (hp.flipped.finite_angles hd))).subset
  rintro ⟨_|_,y⟩ hy
  · exact ⟨mem_univ _,.inl hy⟩
  · exact ⟨mem_univ _,.inr hy⟩

theorem double_weight {f : Circle → ℤ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : View, f v.2) = 2 * ∑ᶠ y, f y := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ ×ˢ hf.toFinset) _ (by
    intro v hv; exact Finset.mem_product.mpr ⟨Finset.mem_univ _,hf.mem_toFinset.mpr hv⟩),
    finsum_eq_sum_of_support_subset (s := hf.toFinset) f (fun _ h => hf.mem_toFinset.mpr h),
    Finset.sum_product,Fintype.sum_bool,two_mul]

theorem count_views (hn : 0 < n) (h5 : ¬5 ∣ n) :
    ¬5 ∣ ∑ᶠ v : View, weight (hit n v.2 0 + hit n (-v.2) 0) := by
  have hr := root_primitive hn
  have hf := (hit_count hn hr (fun _ => 0)).1
  have hh : HasFiniteSupport (fun y : Circle => weight (hit n (-y) 0)) :=
    HasFiniteSupport.comp_of_injective (f := fun y : Circle => weight (hit n y 0)) (g := Neg.neg) neg_injective hf
  have ht : HasFiniteSupport (fun y : Circle => weight (hit n y 0 + hit n (-y) 0)) := by
    simp only [map_add]; exact hf.fun_add hh
  rw [double_weight ht,hit_total hn hr (fun _ => 0)]; omega

end Hepta
