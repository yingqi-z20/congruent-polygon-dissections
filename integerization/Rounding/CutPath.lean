module

public import Rounding.CutBasic

@[expose] public section

/-! Move each coordinate toward its destination at unit speed, stopping
individually once it arrives. The walk stays inside the box. Recording
its time, position and total displacement recovers both endpoints. -/

noncomputable section
namespace Rounding.Graph.Cut
open scoped Classical

variable {d L B : ℕ} {V E : Type} {G : Graph V E}

def progress (v : Grid d) (i : ℕ) : Grid d :=
  fun k => max (-(i:ℤ)) (min (v k) (i:ℤ))

def point (x y : Grid d) (i : ℕ) : Grid d :=
  x + progress (y-x) i

theorem start (x y : Grid d) : point x y 0 = x := by
  ext k
  simp only [point,progress,Pi.add_apply,Pi.sub_apply]
  omega

theorem finish {x y : Grid d} (hx : x ∈ box 0 L) (hy : y ∈ box 0 L) :
    point x y (2*L) = y := by
  ext k
  have hx' := mem_box.mp hx k
  have hy' := mem_box.mp hy k
  simp only [point,progress,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,sub_zero,abs_le] at *
  omega

theorem displacement {x y : Grid d} (hx : x ∈ box 0 L) (hy : y ∈ box 0 L) :
    y-x ∈ box 0 (2*L) := by
  rw [mem_box]
  intro k
  have hx' := mem_box.mp hx k
  have hy' := mem_box.mp hy k
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,abs_le] at *
  omega

theorem inside {x y : Grid d} (hx : x ∈ box 0 L) (hy : y ∈ box 0 L) (i : ℕ) :
    point x y i ∈ box 0 L := by
  rw [mem_box]
  intro k
  have hx' := mem_box.mp hx k
  have hy' := mem_box.mp hy k
  simp only [point,progress,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,sub_zero,abs_le] at *
  omega

theorem step (x y : Grid d) (i : ℕ) : point x y (i+1) ∈ box (point x y i) 1 := by
  rw [mem_box]
  intro k
  simp only [point,progress,Pi.add_apply,Pi.sub_apply,abs_le]
  omega

/-- If no crossing occurs near a point of the grid walk, membership in U
propagates between all consecutive fibres and within the final fibre. -/
theorem hit {π : V → Grid d} {q : Finset V} {a : Finset E} {U : Set V}
    (hbox : q.image π = box (0 : Grid d) L)
    (hlift : ∀ x ∈ q, ∀ y ∈ q, π y ∈ box (π x) 1 →
      x ∈ U → y ∉ U → ∃ e ∈ a, G.Cross U e ∧ π (G.src e) ∈ box (π x) (B^2))
    {x y : V} (hx : x ∈ q) (hy : y ∈ q) (hu : x ∈ U) (hv : y ∉ U) :
    ∃ i ≤ 2*L, ∃ e ∈ a, G.Cross U e ∧ π (G.src e) ∈ box (point (π x) (π y) i) (B^2) := by
  have hx' := hbox ▸ Finset.mem_image_of_mem π hx
  have hy' := hbox ▸ Finset.mem_image_of_mem π hy
  by_contra h
  have keep {i : ℕ} (hi : i ≤ 2*L) {z w : V} (hz : z ∈ q) (hw : w ∈ q)
      (he : π z = point (π x) (π y) i) (hu' : z ∈ U)
      (hn : π w ∈ box (π z) 1) : w ∈ U := by
    by_contra hw'
    exact h ⟨i,hi,by rw [← he]; exact hlift z hz w hw hn hu' hw'⟩
  have reach (i : ℕ) (hi : i ≤ 2*L) :
      ∃ z ∈ q, π z = point (π x) (π y) i ∧ z ∈ U := by
    induction i with
    | zero => exact ⟨x,hx,(start _ _).symm,hu⟩
    | succ i ih =>
      obtain ⟨z,hz,he,hu'⟩ := ih (by omega)
      have hm := inside hx' hy' (i+1)
      rw [← hbox] at hm
      obtain ⟨w,hw,he'⟩ := Finset.mem_image.mp hm
      exact ⟨w,hw,he',keep (by omega) hz hw he hu' (by rw [he,he']; exact step _ _ _)⟩
  obtain ⟨z,hz,he,hu'⟩ := reach (2*L) le_rfl
  exact hv (keep le_rfl hz hy he hu' (by rw [he,finish hx' hy']; simp))

end Rounding.Graph.Cut
