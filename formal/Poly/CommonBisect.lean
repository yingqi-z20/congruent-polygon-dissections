module

public import Poly.CommonNecessity
public import Poly.Tiling

@[expose] public section

/-! Realizing any prescribed symmetry axis. The prototype is the union of
all rotational images of one fundamental cell. Its reflection consists
precisely of the remaining n cells. -/

noncomputable section
namespace Poly.Common
open Set Hepta Complex
open scoped ComplexConjugate
variable {n : ℕ} {d : ℂ} {T : Set ℂ}

private theorem mirror_label (hn : 0 < n) (hd : d ≠ 0) (hu : (d / conj d)^n = 1)
    (i : Fin n) :
    ∃ j : Fin n, (sym n (false, j)).trans (axis d hd) = sym n (true, i) := by
  let : NeZero n := ⟨hn.ne'⟩
  have he : (conj (root n ^ i.val / (d / conj d)))^n = 1 := by
    rw [← map_pow, div_pow, root_pow_n hn, hu, div_one, map_one]
  obtain ⟨j, hj, he'⟩ := (root_primitive hn).eq_pow_of_pow_eq_one he
  refine ⟨⟨j, hj⟩, IsometryEquiv.ext fun z => ?_⟩
  rw [IsometryEquiv.trans_apply, axis_apply, sym_apply, sym_apply]
  simp only [Bool.false_eq_true, ite_false, ite_true, he', map_mul, conj_conj]
  rw [← mul_assoc, mul_div_cancel₀ _ (div_ne_zero hd (conj_ne hd))]

/-- A common prototype works for every mirror axis. The placements consist
of the identity and the reflection through the specified line. -/
theorem bisect_cell (hn : 0 < n) (hd : d ≠ 0) (hu : (d / conj d)^n = 1)
    (hc : Cell T) (ht : Tiling (frame n 1) (fun a => sym n a '' T)) :
    ∃ D : Dissection n 2, D.f 0 = IsometryEquiv.refl ℂ ∧ D.f 1 = axis d hd := by
  let f : Fin 2 → Iso := ![IsometryEquiv.refl ℂ, axis d hd]
  let A := fun j : Fin n => sym n (false, j) '' T
  have ha (j) : Region (A j) := (region_cell hc).image _
  have hi (a : Bool × Fin n) : (interior (sym n a '' T)).Nonempty := by
    rw [← iso_int]
    exact hc.thick.image _
  have hb : Tiling (frame n 1) (fun p : Fin 2 × Fin n => f p.1 '' A p.2) := by
    refine ht.relabel hi ?_ (by simp)
    rintro ⟨b, i⟩
    cases b
    · refine ⟨(0, i), ?_⟩
      change (fun z : ℂ => z) '' A i = A i
      exact image_id' _
    · obtain ⟨j, he⟩ := mirror_label hn hd hu i
      refine ⟨(1, j), ?_⟩
      change axis d hd '' (sym n (false, j) '' T) = sym n (true, i) '' T
      rw [← he, image_image]
      rfl
  have h : Tiling (frame n 1) (fun i => f i '' (⋃ j, A j)) := by
    simp_rw [image_iUnion]
    exact Tiling.group (B := fun i j => f i '' A j) hb
      (fun i j => ((ha j).image _).closed)
  let j : Fin n := ⟨0, hn⟩
  have hthick : (interior (⋃ j, A j)).Nonempty :=
    (hi (false, j)).mono (interior_mono (subset_iUnion A j))
  exact ⟨⟨_, f, region_iUnion ha, hthick, h.cover, h.apart⟩, rfl, rfl⟩

end Poly.Common
