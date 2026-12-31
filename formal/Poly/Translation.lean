module

public import Poly.TranslationClasses
public import Poly.TranslationGroups
public import Poly.HexStripWinding
public import Poly.SectorLiftMotion

@[expose] public section

/-! Translation multiplicities and the single-prototype classification
from pent6/平移类下界.md. The square construction below retains the
translations themselves, not just the existence of a dissection. -/

noncomputable section
namespace Poly.Translation
open Hepta Set HexStrip

variable {n k : ℕ}

theorem only_square (hn : 3 ≤ n) (hk : 1 < k) {Q : Set ℂ} (hQ : Region Q)
    (t : Fin k → ℂ) (T : Tiling (frame n 1) (fun i => shift (t i) Q)) :
    n = 4 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hm (a : Unit) : p ∣ mult (fun _ : Fin k => ()) a := by
    cases a
    simpa [mult,Nat.card_eq_fintype_card,Fintype.card_subtype] using hd
  have hc := classes hn hp (fun _ => ()) (fun _ => Q) t (fun _ => hQ) T hm
  by_contra hne
  exact (by decide : ¬ 2 ≤ Fintype.card Unit) ((two_le_bound hn hne).trans hc)

private theorem square_frame :
    ∃ u v : ℂ, u ≠ 0 ∧ height u v ≠ 0 ∧ para 1 u v = frame 4 1 := by
  let u := root 4 - 1
  let v := root 4 * u
  have hu : u ≠ 0 :=
    sub_ne_zero.mpr ((root_primitive (show 0 < 4 by decide)).ne_one (by decide))
  have hv : 0 < height u v := by
    change 0 < (root 4 * u / u).im
    rw [mul_div_cancel_right₀ _ hu]
    exact sec_root_im_pos (by decide)
  have h₂ : root 4 ^ 2 = -1 := Poly.Lift.root_half (d := 2) le_rfl
  have h₃ : root 4 ^ 3 = -(root 4) := by rw [pow_succ,h₂,neg_one_mul]
  have h₄ : root 4 ^ 4 = 1 := (root_primitive (by decide : 0 < 4)).pow_eq_one
  have ht : Tiling (frame 4 1) (fun _ : Fin 1 => para 1 u v) := by
    apply Rotating.tiling (by decide) (fun _ => 1) (fun _ => u) (fun _ => v)
      (fun _ => hu) (fun _ => hv)
    intro z
    have he : 1 + u = root 4 := add_sub_cancel ..
    have he' : 1 + u + v = -1 := by
      rw [he,← h₂]
      unfold v u
      ring
    have he'' : 1 + v = -(root 4) := by rw [show 1+v = 1+u+v-u by abel,he']; unfold u; ring
    rw [Fin.sum_univ_one,Rotating.boundary,he',he'',he]
    norm_num [Fin.sum_univ_succ,h₂,h₃,h₄]
    ring
  exact ⟨u,v,hu,hv.ne',by simpa only [iUnion_const] using ht.cover⟩

/-- Split the square into k closed strips parallel to one side. -/
theorem square (hk : 0 < k) :
    ∃ (Q : Set ℂ) (t : Fin k → ℂ), Cell Q ∧
      Tiling (frame 4 1) (fun i => shift (t i) Q) := by
  obtain ⟨u,v,hu,hv,he⟩ := square_frame
  have ha : (1/(k:ℝ)) ≠ 0 := (one_div_pos.mpr (by exact_mod_cast hk : 0 < (k:ℝ))).ne'
  refine ⟨para 1 ((1/(k:ℝ)) • u) v,fun i => (i.val / (k:ℝ)) • u,
    para_cell _ (smul_ne_zero ha hu) (by rw [height_scale_axis]; exact div_ne_zero hv ha),?_⟩
  rw [← he]
  exact split_para hk hu hv 1

/-- With at least two copies, a regular polygon can be tiled by translates
of one polygonal union exactly when it is a square. The isometries in
the original Euclidean model are literally translations. -/
theorem pure_iff (hn : 3 ≤ n) (hk : 1 < k) :
    (∃ (Q : Set Plane) (t : Fin k → Plane),
      Cuts n Q (fun i => IsometryEquiv.addLeft (t i))) ↔ n = 4 := by
  constructor
  · rintro ⟨Q,t,h⟩
    have hp : 0 < n := by omega
    apply only_square hn hk h.1.transfer.1 (fun i => coords (t i))
    have he (i : Fin k) : (h.dissection hp).part i = shift (coords (t i)) (coords '' Q) := by
      change toComplex (IsometryEquiv.addLeft (t i)) '' (coords '' Q) = _
      simp [toComplex,shift,image_image,coordinates_add]
    rw [← funext he]
    exact (h.dissection hp).tiling
  · rintro rfl
    obtain ⟨Q,t,hQ,hT⟩ := square (show 0 < k by omega)
    let D : Dissection 4 k := ⟨Q,fun i => IsometryEquiv.addLeft (t i),
      region_cell hQ,hQ.thick,hT.cover,hT.apart⟩
    have he (i) : toPlane (D.f i) = IsometryEquiv.addLeft (coords.symm (t i)) := by
      apply IsometryEquiv.ext
      intro z
      apply coords.injective
      change coords (coords.symm (t i + coords z)) = coords (coords.symm (t i) + z)
      rw [coordinates_add,coords.apply_symm_apply,coords.apply_symm_apply]
    exact ⟨coords.symm '' Q,fun i => coords.symm (t i),by
      simpa only [he] using D.cuts (by decide)⟩

end Poly.Translation
