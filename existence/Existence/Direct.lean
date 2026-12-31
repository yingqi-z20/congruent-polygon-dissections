module

public import Poly.Euclidean
public import Poly.HexStripPositive
public import Poly.Translation
public import Poly.Touch
public import Poly.TriGrid

/-! Orientation-preserving witnesses. We retain the placements when grouping
the sectors of `Poly.Touch` and the opposite strips of `Poly.HexStripPaired`.
In the second construction only the *order* of the opposite subdivisions is
reversed. Each motion of the whole prototype is a translation and a rotation. -/

@[expose] public section
noncomputable section

namespace Existence
open Hepta Poly Set

/-- In complex coordinates these are precisely rotations and translations. -/
def Direct (f : Iso) : Prop := ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, f z = a * z + b

def SplitsDirect (n k : ℕ) : Prop := ∃ D : Dissection n k, ∀ i, Direct (D.f i)

/-- Directness in the original Euclidean model, expressed in its orthonormal chart. -/
def AdmitsDirect (n k : ℕ) : Prop :=
  ∃ (P : Set Plane) (f : Fin k → (Plane ≃ᵢ Plane)), Cuts n P f ∧ ∀ i, Direct (toComplex (f i))

variable {n k d t h : ℕ}

theorem splitsDirect_iff_admitsDirect (hn : 0 < n) :
    SplitsDirect n k ↔ AdmitsDirect n k := by
  constructor
  · rintro ⟨D,hd⟩
    refine ⟨_,_,D.cuts hn,fun i => ?_⟩
    have e : toComplex (toPlane (D.f i)) = D.f i := by
      ext z
      simp [toComplex, toPlane]
    rw [e]
    exact hd i
  · rintro ⟨P,f,hp,hf⟩
    exact ⟨hp.dissection hn,hf⟩

theorem SplitsDirect.admits (hn : 0 < n) (h : SplitsDirect n k) : Poly.Admits n k := by
  obtain ⟨D,_⟩ := h
  exact (splits_iff_admits hn).mp ⟨D⟩

theorem Direct.trans {f g : Iso} (hf : Direct f) (hg : Direct g) : Direct (f.trans g) := by
  obtain ⟨a,b,ha,hf⟩ := hf
  obtain ⟨c,d,hc,hg⟩ := hg
  refine ⟨c*a,c*b+d,by rw [norm_mul, ha, hc, one_mul],fun z => ?_⟩
  rw [IsometryEquiv.trans_apply,hf,hg]
  ring

theorem Direct.addLeft (c : ℂ) : Direct (IsometryEquiv.addLeft c) :=
  ⟨1,c,norm_one,fun z => by simp [add_comm]⟩

theorem Direct.spin (hn : 0 < n) (j : ℕ) : Direct (HexStrip.Rotating.spin hn j) :=
  ⟨root n ^ j,0,by simp [root],fun z => by simp [HexStrip.Rotating.spin_apply]⟩

/-- Group the images of a finite nonempty family of regions into one
possibly disconnected prototype. No assumption about the seams is needed. -/
theorem SplitsDirect.of_blocks {ι κ : Type*} [Fintype ι] [Finite κ] [Nonempty κ]
    (f : ι → Iso) (C : κ → Set ℂ) (hf : ∀ i, Direct (f i))
    (hc : ∀ j, Region (C j)) (ht : ∀ j, (interior (C j)).Nonempty)
    (h : Tiling (frame n 1) (fun p : ι × κ => f p.1 '' C p.2))
    (hk : Fintype.card ι = k) : SplitsDirect n k := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  have H : Tiling (frame n 1) (fun i => f i '' (⋃ j, C j)) := by
    simp_rw [image_iUnion]
    exact Tiling.group (B := fun i j => f i '' C j) h (fun i j => ((hc j).image _).closed)
  let e := (Fintype.equivFinOfCardEq hk).symm
  exact ⟨⟨_,fun i => f (e i),region_iUnion hc,(ht j).mono (interior_mono (subset_iUnion C j)),
    (H.reindex e).cover,(H.reindex e).apart⟩,fun i => hf (e i)⟩

open HexStrip HexStrip.Rotating

/-- Group consecutive sectors, using exactly the rotations through multiples
of the angle of one group. -/
theorem direct_of_dvd (hn : 3 ≤ n) (hk : k ∣ n) : SplitsDirect n k := by
  obtain ⟨d,he⟩ := hk
  have hn' : 0 < n := by omega
  have hd := Nat.pos_of_mul_pos_left (show 0 < k*d from he ▸ hn')
  let : NeZero d := ⟨hd.ne'⟩
  let C (j : Fin d) := spin hn' j.val '' TriGrid.tri 0 1 (root n)
  let f (i : Fin k) := spin hn' (i.val*d)
  have ht := TriGrid.sector_interior hn
  refine SplitsDirect.of_blocks f C (fun _ => Direct.spin _ _)
    (fun _ => (region_cell (TriGrid.triangle_cell ht)).image _)
    (fun j => by simp only [C,← iso_int]; exact ht.image _) ?_ (Fintype.card_fin k)
  apply (TriGrid.sector_rotations hn).relabel
  · intro i
    rw [← iso_int]
    exact ht.image _
  · intro l
    obtain ⟨i,j,hij⟩ := Fundamental.row he hd l
    refine ⟨(i,j),?_⟩
    change spin hn' (i.val*d) '' (spin hn' j.val '' _) = _
    rw [image_image]
    apply image_congr
    intro z _
    simp [spin_apply,Common.sym_apply,← mul_assoc,← pow_add,hij]
  · simp [he]

namespace Paired

/-- The two opposite components are related by a fixed half turn.
The translated index of the second component runs in reverse. -/
private theorem reverse_translation (hd : 2 ≤ d) (ht : 0 < t) (w : ℂ)
    (i : Fin t) (a : Fin d) (z : ℂ) :
    let R := spin (show 0 < 2*d by omega)
    R a.val (translation w i (R d (translation w (Fin.rev ⟨0,ht⟩) z))) =
      R (a.val+d) (translation w i.rev z) := by
  have e : (((Fin.rev ⟨0,ht⟩).val : ℝ) / t) =
      (i.val : ℝ)/t + (i.rev.val : ℝ)/t := by
    rw [← add_div,← Nat.cast_add]
    congr 2
    simp only [Fin.val_rev]
    omega
  simp only [translation,IsometryEquiv.addLeft_apply,spin_apply,pow_add,
    Poly.Lift.root_half hd,e,add_smul]
  ring

/-- Any cyclic tiling by an even number of these rows admits the pairing,
regardless of the number of parallelograms making up a row. -/
theorem rows {m : ℕ} (hd : 2 ≤ d) (ht : 0 < t) (hm : 0 < m)
    (w : ℂ) (p v : Fin m → ℂ) (hw : w ≠ 0) (hv : ∀ l, height w (v l) ≠ 0)
    (h : Tiling (frame n 1) (fun x : Fin (2*d) × Fin m =>
      spin (show 0 < 2*d by omega) x.1.val '' para (p x.2) w (v x.2))) :
    SplitsDirect n (t*d) := by
  let R := spin (show 0 < 2*d by omega)
  let C (l : Fin m) := para (p l) ((1/(t:ℝ)) • w) (v l)
  let A (x : Fin (2*d) × Fin m) (i : Fin t) := R x.1.val '' (translation w i '' C x.2)
  have hcut := h.bind (B := A) (fun x => (split_para ht hw (hv x.2) (p x.2)).image (R x.1.val))
  let g := (translation w (Fin.rev ⟨0,ht⟩)).trans (R d)
  let B (y : Bool × Fin m) : Set ℂ := bif y.1 then C y.2 else g '' C y.2
  let f (x : Fin t × Fin d) := (translation w x.1).trans (R x.2.val)
  have ht' : (1/(t:ℝ)) ≠ 0 := (one_div_pos.mpr (by exact_mod_cast ht : (0:ℝ) < t)).ne'
  have hc (l : Fin m) : Cell (C l) := para_cell _ (smul_ne_zero ht' hw)
    (by rw [height_scale_axis]; exact div_ne_zero (hv l) ht')
  have hb (y) : Region (B y) ∧ (interior (B y)).Nonempty := by
    obtain ⟨b,l⟩ := y
    cases b
    · change Region (g '' C l) ∧ (interior (g '' C l)).Nonempty
      rw [← iso_int]
      exact ⟨(region_cell (hc l)).image _,(hc l).thick.image _⟩
    · exact ⟨region_cell (hc l),(hc l).thick⟩
  let : Nonempty (Bool × Fin m) := ⟨(true,⟨0,hm⟩)⟩
  refine SplitsDirect.of_blocks f B
    (fun x => (Direct.addLeft _).trans (Direct.spin _ _)) (fun j => (hb j).1)
    (fun j => (hb j).2) ?_ (by simp)
  apply hcut.relabel
  · rintro ⟨⟨a,l⟩,i⟩
    change (interior (R a.val '' (translation w i '' C l))).Nonempty
    rw [← iso_int,← iso_int]
    exact ((hc l).thick.image _).image _
  · rintro ⟨⟨a,l⟩,i⟩
    by_cases ha : a.val < d
    · refine ⟨((i,⟨a.val,ha⟩),true,l),?_⟩
      change ((translation w i).trans (R a.val)) '' C l = R a.val '' (translation w i '' C l)
      rw [image_image]
      rfl
    · let j : Fin d := ⟨a.val-d,by omega⟩
      refine ⟨((i.rev,j),false,l),?_⟩
      change ((translation w i.rev).trans (R j.val)) '' (g '' C l) =
        R a.val '' (translation w i '' C l)
      rw [image_image,image_image]
      apply image_congr
      intro z _
      have he := reverse_translation hd ht w i.rev j z
      dsimp only at he
      rw [Fin.rev_rev,show j.val+d = a.val by dsimp [j]; omega] at he
      exact he
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring

end Paired

/-- The regular `2d`-gon admits every positive multiple of `d`, using
only the first `d` rotations and translations. -/
theorem even_half_multiple_direct (hd : 2 ≤ d) (ht : 0 < t) :
    SplitsDirect (2*d) (t*d) := by
  have h : 3 ≤ 2*d := by omega
  have hm : 2*(d-1) < 2*d := by omega
  have hv (l : Fin (d-1)) : height (width d) (leg (2*d) (width d) 0 l.val) ≠ 0 := by
    simpa only [pow_zero,one_mul] using (leg_pos h hm (width_ne hd) 0 l).ne'
  exact Paired.rows hd ht (show 0 < d-1 by omega) (width d)
    (fun l => point (2*d) (width d) 1 l.val) (fun l => leg (2*d) (width d) 0 l.val)
    (width_ne hd) hv (construct_tiling h h hm (width_ne hd) (even_balance hd))

theorem direct_even (hn : 4 ≤ n) (he : Even n) (hk : 0 < k) (hd : n ∣ 2*k) :
    SplitsDirect n k := by
  obtain ⟨d,rfl⟩ := he
  rw [← two_mul] at hd ⊢
  obtain ⟨t,ht⟩ := Nat.dvd_of_mul_dvd_mul_left zero_lt_two hd
  rw [ht,mul_comm d t]
  exact even_half_multiple_direct (by omega) (Nat.pos_of_mul_pos_left (ht ▸ hk))

theorem direct_sector_square (hn : 3 ≤ n) (hh : 0 < h) :
    SplitsDirect n (n*h^2) := by
  obtain ⟨D,_,hf⟩ := TriGrid.sector_grid hn hh
  exact ⟨D,hf⟩

theorem direct_triangle_square (hh : 0 < h) : SplitsDirect 3 (h^2) := by
  obtain ⟨D,_,hf⟩ := triangle_square_parallel hh
  refine ⟨D,fun i => ?_⟩
  obtain ⟨u,h|h⟩ := hf i
  · exact ⟨1,u,norm_one,fun z => by simp [h]⟩
  · exact ⟨-1,u,by simp,fun z => by simp [h]⟩

theorem direct_square (hk : 0 < k) : SplitsDirect 4 k := by
  obtain ⟨Q,v,hq,ht⟩ := Poly.Translation.square hk
  exact ⟨⟨Q,fun i => IsometryEquiv.addLeft (v i),region_cell hq,hq.thick,ht.cover,ht.apart⟩,
    fun i => Direct.addLeft (v i)⟩

/-- Both divisibility constructions in the Euclidean model. In the second
branch the parity assumption applies to the number of sides. -/
theorem admitsDirect_of_divisibility (hn : 3 ≤ n) (hk : 0 < k)
    (hd : k ∣ n ∨ (Even n ∧ n ∣ 2*k)) : AdmitsDirect n k := by
  apply (splitsDirect_iff_admitsDirect (by omega : 0 < n)).mp
  rcases hd with hd|⟨he,hd⟩
  · exact direct_of_dvd hn hd
  · exact direct_even (by obtain ⟨a,ha⟩ := he; omega) he hk hd

end Existence
