module

public import Rounding.Motion
public import Rounding.WallBasic
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Lexicographic choice of a representative of a finite orbit. The
choice among tied minimizers depends only on their set of group elements.
Freeness rules out ties wherever equivariance is required. -/

noncomputable section
namespace Rounding.Frame
open scoped Classical
open Set

variable {H : Type} [Group H] (g : H →* (ℂ ≃ₗᵢ[ℝ] ℂ)) {D : Set ℂ}

theorem act_mul (a b : H) (x : ℂ) : g (a * b) x = g a (g b x) := by
  rw [map_mul]
  rfl

theorem act_one (x : ℂ) : g 1 x = x := by
  rw [map_one]
  rfl

def key (x : ℂ) (a : H) : ℝ ×ₗ ℝ := toLex ((g a x).re, (g a x).im)

def best (x : ℂ) : Set H := {a | ∀ b, key g x a ≤ key g x b}

def pick (s : Set H) : H := if hs : s.Nonempty then hs.some else 1

/-- The group element sending the point to its canonical representative. -/
def norm (x : ℂ) : H := pick (best g x)

variable [Fintype H]

theorem norm_le (x : ℂ) (a : H) : key g x (norm g x) ≤ key g x a := by
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_min_image (key g x) Finset.univ_nonempty
  have hn : (best g x).Nonempty := ⟨u, fun b => hu b (Finset.mem_univ _)⟩
  rw [norm, pick, dite_eq_left hn]
  exact hn.some_mem a

theorem piecewise_norm : Piecewise univ (norm g) := by
  let q (a : H) := (g a).toLinearMap.toAffineMap
  let diff (l : Motion.Form) (ab : H × H) := l.comp (q ab.2) - l.comp (q ab.1)
  let r := diff Complex.reLm.toAffineMap
  let i := diff Complex.imLm.toAffineMap
  refine ⟨Finset.univ.image r ∪ Finset.univ.image i, ?_⟩
  intro x _ y _ ht
  have hr (a b : H) : (g a x).re < (g b x).re ↔ (g a y).re < (g b y).re := by
    have hh : 0 < (g b x).re - (g a x).re ↔ 0 < (g b y).re - (g a y).re :=
      ht (r (a,b)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rwa [sub_pos, sub_pos] at hh
  have hi (a b : H) : (g a x).im < (g b x).im ↔ (g a y).im < (g b y).im := by
    have hh : 0 < (g b x).im - (g a x).im ↔ 0 < (g b y).im - (g a y).im :=
      ht (i (a,b)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rwa [sub_pos, sub_pos] at hh
  apply congrArg pick
  ext a
  change (∀ b, key g x a ≤ key g x b) ↔ ∀ b, key g y a ≤ key g y b
  simp only [key, Prod.Lex.toLex_le_toLex]
  simp only [le_antisymm_iff, ← not_lt, hr, hi]

/-- The two normalizations choose the same orbit point everywhere,
including points with a nontrivial stabilizer. -/
theorem representative (x : ℂ) (h : H) :
    g (norm g (g h x) * h) x = g (norm g x) x := by
  have ha : key g x (norm g (g h x) * h) ≤ key g x (norm g x) := by
    have hk := norm_le g (g h x) (norm g x * h⁻¹)
    have e (a : H) : key g (g h x) a = key g x (a * h) := by
      simp only [key, act_mul]
    rwa [e, e, inv_mul_cancel_right] at hk
  have he := toLex.injective (le_antisymm ha (norm_le g x _))
  exact Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem norm_mul (free : ∀ x ∈ D, ∀ h : H, g h x = x → h = 1)
    (x : ℂ) (hx : x ∈ D) (h : H) : norm g (g h x) * h = norm g x := by
  apply inv_mul_eq_one.mp
  apply free x hx
  rw [act_mul, ← representative g x h, ← act_mul, inv_mul_cancel, act_one]

end Rounding.Frame
