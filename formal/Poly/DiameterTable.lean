module

public import Poly.DiameterArea
public import Poly.DiameterMotion
public import Poly.OrbitMotion
public import Poly.Tiling

@[expose] public section

/-! Dihedral symmetrisation. A placement may have either sign relative to
a symmetry of the frame. Algebraic-integer translations are allowed. -/

noncomputable section
namespace Poly.Diam
open Hepta Set Complex Function Common
open scoped ComplexConjugate

variable {n k : ℕ} {P : Set ℂ} {V : Set ℂ → ℂ}

def signed (b : Bool) (P : Set ℂ) : Set ℂ := if b then opposite P else P

/-- A common prototype and one uniform choice of signs for all valuations. -/
structure Table (n k : ℕ) where
  D : Dissection n k
  Q : Set ℂ
  shape : Region Q
  sign : Fin k → Bool
  place : ∀ i : Fin k, ∃ a : Bool × Fin n, ∃ t : ℂ, Intg t ∧
    D.part i = shift t (sym n a '' signed (sign i) Q)

theorem crown_intg {x : ℂ} (hn : 0 < n) (hx : x ∈ crown n 1) : Intg x :=
  root_intg hn ((show x^n = 1^n from hx).trans (one_pow _))

theorem table_of_diameter (D : Dissection n k) (hn : 1 < n)
    (hd : Metric.diam D.P = Metric.diam (frame n 1)) : Nonempty (Table n k) := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨i, _⟩ := D.covered (subset_convexHull ℝ (crown n 1) (show (1 : ℂ) ∈ crown n 1 from rfl))
  obtain ⟨x, _, y, _, _, _, _, _, hj⟩ := D.diameter_placements hn hd i
  have hex (j : Fin k) : ∃ b, ∃ a : Bool × Fin n, ∃ t : ℂ, Intg t ∧
      D.part j = shift t (sym n a '' signed b (D.part i)) := by
    obtain ⟨hx, hy, _, u, c, hu, he⟩ := hj j
    obtain ⟨l, hl, hpow⟩ := (root_primitive hn').eq_pow_of_pow_eq_one
      (show (u : ℂ)^n = 1 from Eq.trans hu (one_pow _))
    let a : Bool × Fin n := (c, ⟨l, hl⟩)
    have ha (z : ℂ) : sym n a z = u * (if c then conj z else z) := by
      rw [sym_apply]
      exact congrArg (· * (if c then conj z else z)) hpow
    rw [← D.rel_part i j]
    rcases he with h | h
    · refine ⟨false, a, 0, isIntegral_zero, ?_⟩
      rw [shift_zero]
      have heq : D.rel i j = sym n a := IsometryEquiv.ext fun z => (h z).trans (ha z).symm
      rw [heq]
      rfl
    · refine ⟨true, a, D.rel i j x + D.rel i j y,
        (crown_intg hn' hx).add (crown_intg hn' hy), ?_⟩
      simp only [signed, ite_true, opposite, shift, image_image, sym_neg]
      simp only [ha]
      exact congrArg (fun f : ℂ → ℂ => f '' D.part i)
        (funext fun z => (h z).trans (sub_eq_add_neg ..))
  choose b hb using hex
  exact ⟨⟨D, D.part i, D.region i, b, hb⟩⟩

theorem sym_intg (hn : 0 < n) (a : Bool × Fin n) {x : ℂ} (hx : Intg x) :
    Intg (sym n a x) := by
  rw [sym_apply]
  apply (root_intg hn (root_pow_n hn a.2.val)).mul
  split
  · exact intg_conj hx
  · exact hx

/-- The unnormalised sum over a dihedral group. -/
def avg (n : ℕ) (V : Set ℂ → ℂ) (P : Set ℂ) : ℂ :=
  ∑ a : Bool × Fin n, V (sym n a '' P)

theorem avg_shift (hn : 0 < n) (hV : Stable V) (hp : Region P) {s : ℂ} (hs : Intg s) :
    avg n V (shift s P) = avg n V P := by
  apply Finset.sum_congr rfl
  intro a _
  have he : sym n a '' shift s P = shift (sym n a s) (sym n a '' P) := by
    simp only [shift, image_image, sym_add]
  rw [he]
  exact hV.shift (hp.image _) (sym_intg hn _ hs)

theorem avg_motion (hn : 0 < n) (V : Set ℂ → ℂ) (P : Set ℂ) (a : Bool × Fin n) :
    avg n V (sym n a '' P) = avg n V P := by
  obtain ⟨e, he⟩ := sym_right_perm hn (sym n a) (sym_zero _) (sym_frame hn _)
  apply Fintype.sum_equiv e
  intro i
  rw [he, image_image]
  rfl

theorem avg_opp (n : ℕ) (V : Set ℂ → ℂ) (P : Set ℂ) :
    avg n (fun S => V (opposite S)) P = avg n V (opposite P) := by
  simp only [avg, opposite, image_image, sym_neg]

theorem stable_opp (hV : Stable V) : Stable (fun S => V (opposite S)) := by
  constructor
  · intro m S A hc hp
    exact hV.add (hc.image (IsometryEquiv.neg ℂ)) (fun i => region_opp (hp i))
  · intro S s hp hs
    rw [opposite_shift]
    exact hV.shift (region_opp hp) hs.neg

end Poly.Diam
