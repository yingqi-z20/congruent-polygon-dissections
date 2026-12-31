module

public import Poly.AreaFrame

@[expose] public section

/-! The finite-angle hypothesis is imposed on the linear parts of the
actual placements. Reflections are allowed throughout. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Function Diam
open scoped ComplexConjugate

variable {R : RingC} {n k : ℕ} {g h : Iso} {G : Subgroup Iso}

def linear (g : Iso) : Iso := g.trans (IsometryEquiv.addLeft (-(g 0)))

@[simp] theorem linear_apply (g : Iso) (z : ℂ) : linear g z = g z - g 0 := by
  rw [linear,IsometryEquiv.trans_apply,IsometryEquiv.addLeft_apply,sub_eq_add_neg,add_comm]

@[simp] theorem linear_zero (g : Iso) : linear g 0 = 0 := by simp

theorem split_iso (g : Iso) (z : ℂ) : g z = g 0 + linear g z := by simp

theorem centered_form (hg : g 0 = 0) : (∀ z, g z = g 1 * z) ∨ (∀ z, g z = g 1 * conj z) := by
  obtain ⟨u,b,hu⟩ := iso_form g
  simp only [hg,zero_add] at hu
  cases b
  · exact .inl (by intro z; simp [hu])
  · exact .inr (by intro z; simp [hu])

theorem centered_add (hg : g 0 = 0) (x y : ℂ) : g (x+y) = g x + g y := by
  rcases centered_form hg with h | h
  · rw [h,h x,h y,mul_add]
  · rw [h,h x,h y,map_add,mul_add]

theorem centered_unit (hg : g 0 = 0) : ‖g 1‖ = 1 := by
  simpa only [hg,dist_zero_right,norm_one] using g.dist_eq 1 0

def phase (g : Iso) (hg : g 0 = 0) : Circle :=
  ⟨g 1,by change g 1 ∈ Metric.sphere (0:ℂ) 1; rw [mem_sphere_zero_iff_norm]; exact centered_unit hg⟩

theorem centered_frame (hg : g 0 = 0) (n : ℕ) : g '' frame n 1 = frame n (phase g hg) := by
  rw [← turn_frame]
  rcases centered_form hg with h | h
  · exact congrArg (fun f : ℂ → ℂ => f '' frame n 1) (funext h)
  · have h' : g '' frame n 1 = turn (phase g hg) (Hepta.flip (frame n 1)) := by
      rw [turn,Hepta.flip,image_image]
      exact congrArg (fun f : ℂ → ℂ => f '' frame n 1) (funext h)
    rw [h',flip_frame]

theorem centered_inv (hg : g 0 = 0) : g⁻¹ 0 = 0 := by
  simpa only [hg] using g.inv_apply_self 0

theorem centered_mem (hc : ConjClosed R) (hg : g 0 = 0) (h1 : g 1 ∈ R)
    {x : ℂ} (hx : x ∈ R) : g x ∈ R := by
  rcases centered_form hg with h | h
  · rw [h]; exact R.mul_mem h1 hx
  · rw [h]; exact R.mul_mem h1 (hc hx)

theorem centered_inv_mem (hc : ConjClosed R) (hg : g 0 = 0) (h1 : g 1 ∈ R) :
    g⁻¹ 1 ∈ R := by
  have he : g 1 * conj (g 1) = 1 := by
    rw [mul_conj,← Complex.sq_norm,centered_unit hg]; simp
  rcases centered_form hg with h | h
  · have hi : g⁻¹ 1 = conj (g 1) := by
      apply g.injective
      rw [IsometryEquiv.apply_inv_self,h (conj _),he]
    rw [hi]
    exact hc h1
  · have hi : g⁻¹ 1 = g 1 := by
      apply g.injective
      rw [IsometryEquiv.apply_inv_self,h (g 1),he]
    rw [hi]
    exact h1

/-- A containing group is also permitted, if that makes the input
easier to certify. -/
structure Places (D : Dissection n k) (G : Subgroup Iso) : Prop where
  center : ∀ g ∈ G, g 0 = 0
  mem : ∀ i, linear (D.f i) ∈ G

def angles (D : Dissection n k) := Subgroup.closure (range (fun i => linear (D.f i)))

theorem places_angles (D : Dissection n k) : Places D (angles D) := by
  constructor
  · intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      exact linear_zero _
    | one => rfl
    | mul x y _ _ hx hy => rw [IsometryEquiv.mul_apply,hy,hx]
    | inv x _ hx => exact centered_inv hx
  · exact fun i => Subgroup.subset_closure (mem_range_self i)

theorem angles_mem (D : Dissection n k) (hc : ConjClosed R)
    (h : ∀ i, linear (D.f i) 1 ∈ R) (g : Iso) (hg : g ∈ angles D) : g 1 ∈ R := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact h i
  | one => exact R.one_mem
  | mul x y hx _ ha hb => exact centered_mem hc ((places_angles D).center x hx) ha hb
  | inv x hx ha => exact centered_inv_mem hc ((places_angles D).center x hx) ha

end Poly.Area
