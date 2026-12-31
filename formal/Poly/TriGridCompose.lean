module

public import Poly.TriGrid
public import Poly.Scaling

@[expose] public section

/-! Refine a square grid by any congruent dissection of the triangle.
The scaled prototype may have several connected components. -/
noncomputable section
namespace Poly
open Set Hepta TriGrid

variable {n k h : ℕ}

theorem TriGrid.shrink_dissection (hh : 0 < h) (D : Dissection n k) :
    Region (shrink h D.P) ∧ (interior (shrink h D.P)).Nonempty ∧
    ∃ f : Fin k → Iso,
      Tiling (shrink h (frame n 1)) (fun i => f i '' shrink h D.P) := by
  have hs : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let u := Homeomorph.mulLeft₀ (h:ℂ) hs
  refine ⟨scale_region D.shape (inv_ne_zero hs),?_,fun i => scaledIso hs (D.f i),?_⟩
  · change (interior (u.symm '' D.P)).Nonempty
    rw [← u.symm.image_interior]
    exact D.thick.image _
  have he (i : Fin k) : scaledIso hs (D.f i) '' shrink h D.P = u.symm '' D.part i := by
    change scaledIso hs (D.f i) '' (u.symm '' D.P) = u.symm '' (D.f i '' D.P)
    rw [image_image,image_image]
    apply image_congr
    intro z _
    change u.symm (D.f i (u (u.symm z))) = _
    rw [u.apply_symm_apply]
  simp_rw [he]
  exact D.tiling.homeo u.symm

theorem triangle_refine_square (hh : 0 < h) (D : Dissection 3 k) :
    ∃ E : Dissection 3 (k*h^2), E.P = shrink h D.P := by
  obtain ⟨G,hG,_⟩ := triangle_square_parallel hh
  have ht : Tiling (frame 3 1) (fun i => G.f i '' shrink h (frame 3 1)) := by
    rw [← hG]
    exact G.tiling
  obtain ⟨hp,hi,f,hf⟩ := shrink_dissection hh D
  have hT := (TriGrid.refine ht hf).reindex (finProdFinEquiv.symm.trans
    (Equiv.prodComm (Fin k) (Fin (h^2))))
  exact ⟨⟨_,_,hp,hi,hT.cover,hT.apart⟩,rfl⟩

/-- Multiply a feasible number of pieces by any positive square. -/
theorem triangle_mul_square (hh : 0 < h) (hk : Splits 3 k) : Splits 3 (k*h^2) := by
  obtain ⟨D⟩ := hk
  exact ⟨(triangle_refine_square hh D).choose⟩

end Poly
