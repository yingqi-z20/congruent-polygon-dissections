module

public import Poly.HexStripPositive
public import Poly.HexPlaneStripMotion

@[expose] public section

/-! Pair opposite swept strips after reversing the subdivision order.
The two components of the new piece then move together by translation.
No connectedness of the resulting piece is asserted. -/

noncomputable section
namespace Poly
open Hepta Set
namespace HexStrip.Rotating

variable {d t m : ℕ}

private def pairIndex (z : (Fin t × Fin d) × Bool × Fin m) :
    (Fin (2*d) × Fin m) × Fin t :=
  bif z.2.1 then ((⟨z.1.2.val,by omega⟩,z.2.2),z.1.1)
    else ((⟨z.1.2.val+d,by omega⟩,z.2.2),z.1.1.rev)

private theorem pairIndex_bijective :
    Function.Bijective (pairIndex (d := d) (t := t) (m := m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨i,a⟩,b,l⟩ ⟨⟨j,c⟩,e,r⟩ he
    cases b <;> cases e <;>
      simp only [pairIndex,Bool.cond_false,Bool.cond_true,Prod.mk.injEq,Fin.mk_eq_mk,
        Fin.rev_injective.eq_iff] at he <;>
      obtain ⟨⟨h,rfl⟩,h'⟩ := he <;> first | omega | subst j; simp [Fin.ext (by omega : a.val = c.val)]
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring

private def flip (hd : 2 ≤ d) (ht : 0 < t) (w : ℂ) : Iso :=
  (translation w (Fin.rev ⟨0,ht⟩)).trans (spin (show 0 < 2*d by omega) d)

private def place (hd : 2 ≤ d) (w : ℂ) (ij : Fin t × Fin d) : Iso :=
  (translation w ij.1).trans (spin (show 0 < 2*d by omega) ij.2.val)

private theorem place_flip (hd : 2 ≤ d) (ht : 0 < t) (w : ℂ)
    (i : Fin t) (a : Fin d) (z : ℂ) :
    place hd w (i,a) (flip hd ht w z) =
      spin (show 0 < 2*d by omega) (a.val+d) (translation w i.rev z) := by
  have e : (((Fin.rev ⟨0,ht⟩).val : ℝ) / t) =
      (i.val : ℝ)/t + (i.rev.val : ℝ)/t := by
    rw [← add_div,← Nat.cast_add]
    congr 2
    simp only [Fin.val_rev]
    omega
  simp only [place,flip,translation,IsometryEquiv.trans_apply,IsometryEquiv.addLeft_apply,
    spin_apply,pow_add,Poly.Lift.root_half hd,e,add_smul]
  ring

private theorem moved_cell (g : Iso) (p : ℂ) {u v : ℂ} (hu : u ≠ 0) (hv : height u v ≠ 0) :
    Cell (g '' para p u v) := by
  rw [iso_para]
  exact para_cell _ (mt g.toRealLinearIsometryEquiv.map_eq_zero_iff.mp hu) (iso_height_ne g hu hv)

private theorem pair_rows (hd : 2 ≤ d) (ht : 0 < t) (hm : 0 < m)
    (w : ℂ) (p v : Fin m → ℂ) (hw : w ≠ 0) (hv : ∀ l, height w (v l) ≠ 0)
    (h : Tiling (frame (2*d) 1) (fun x : Fin (2*d) × Fin m =>
      spin (show 0 < 2*d by omega) x.1.val '' para (p x.2) w (v x.2))) :
    Splits (2*d) (t*d) := by
  let R (i : ℕ) := spin (show 0 < 2*d by omega) i
  let u := (1/(t:ℝ)) • w
  let C (l : Fin m) := para (p l) u (v l)
  let B (y : Bool × Fin m) : Set ℂ := bif y.1 then C y.2 else flip hd ht w '' C y.2
  let A (x : Fin (2*d) × Fin m) (i : Fin t) := R x.1.val '' (translation w i '' C x.2)
  have hcut := h.bind (B := A) (fun x => (split_para ht hw (hv x.2) (p x.2)).image (R x.1.val))
  have ht' : (1/(t:ℝ)) ≠ 0 := (one_div_pos.mpr (by exact_mod_cast ht : (0:ℝ) < t)).ne'
  have hu : u ≠ 0 := smul_ne_zero ht' hw
  have hv' (l) : height u (v l) ≠ 0 := by
    unfold u
    rw [height_scale_axis]
    exact div_ne_zero (hv l) ht'
  have hb : ∀ y, Cell (B y) := by
    rintro ⟨b,l⟩
    cases b
    · exact moved_cell _ (p l) hu (hv' l)
    · exact para_cell _ hu (hv' l)
  let e := Equiv.ofBijective (pairIndex (d := d) (m := m) (t := t)) pairIndex_bijective
  have eq (z : (Fin t × Fin d) × Bool × Fin m) :
      place hd w z.1 '' B z.2 = A (e z).1 (e z).2 := by
    obtain ⟨⟨i,a⟩,b,l⟩ := z
    cases b
    · change place hd w (i,a) '' (flip hd ht w '' C l) =
        R (a.val+d) '' (translation w i.rev '' C l)
      rw [image_image,image_image]
      exact image_congr (fun z _ => place_flip hd ht w i a z)
    · change place hd w (i,a) '' C l = R a.val '' (translation w i '' C l)
      rw [image_image]
      rfl
  let : Nonempty (Bool × Fin m) := ⟨(true,⟨0,hm⟩)⟩
  refine splits_of_cells (place (t := t) hd w) B hb ?_ (by simp)
  simp_rw [eq]
  exact hcut.reindex e

theorem paired (hd : 2 ≤ d) (ht : 0 < t) : Splits (2*d) (t*d) := by
  have h : 3 ≤ 2*d := by omega
  have hm : 2*(d-1) < 2*d := by omega
  have hv (l : Fin (d-1)) : height (width d) (leg (2*d) (width d) 0 l.val) ≠ 0 := by
    simpa only [pow_zero,one_mul] using (leg_pos h hm (width_ne hd) 0 l).ne'
  exact pair_rows hd ht (show 0 < d-1 by omega) (width d)
    (fun l => point (2*d) (width d) 1 l.val) (fun l => leg (2*d) (width d) 0 l.val)
    (width_ne hd) hv (construct_tiling h h hm (width_ne hd) (even_balance hd))

end HexStrip.Rotating

/-- Pairing opposite strips realizes every positive multiple of half
the number of sides. The paired piece may have disconnected interior. -/
theorem even_half_multiple {d t : ℕ} (hd : 2 ≤ d) (ht : 0 < t) :
    Splits (2*d) (t*d) := HexStrip.Rotating.paired hd ht

theorem square_splits {k : ℕ} (hk : 0 < k) : Splits 4 k := by
  obtain ⟨D,_⟩ := HexStrip.StripDissection.square hk
  exact ⟨D⟩

end Poly
