module

public import Poly.Sector
public import Poly.Tiling

@[expose] public section

/-!
The sector constructions of `octagon/sector/lifting.md`.  The radius is
normalized to one. Each of the four labels collects an arbitrary finite
polygonal union, so several components with the same label may overlap.
-/
noncomputable section
namespace Poly.Lift
open Set Hepta Complex
open scoped ComplexConjugate

abbrev Point := ℝ × ℝ
/-- First bit for the minus sign, second bit for clockwise coordinates. -/
abbrev Label := Bool × Bool

def triangle : Set Point := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- A possibly empty finite union of nondegenerate closed convex polygons. -/
def Patch (S : Set Point) : Prop :=
  ∃ k : ℕ, ∃ V : Fin k → Finset Point,
    (∀ j, (interior (convexHull ℝ (V j : Set Point))).Nonempty) ∧
    S = ⋃ j, convexHull ℝ (V j : Set Point)

structure Template where
  E : Label → Set Point
  polygonal : ∀ l, Patch (E l)
  inside : ∀ l, E l ⊆ triangle

/-- Translate along the real axis, optionally conjugate, then rotate. -/
structure Move where
  turn : ℕ
  flip : Bool
  shift : ℝ

def mirror (b : Bool) : Iso :=
  if b then conjLIE.toIsometryEquiv else IsometryEquiv.refl ℂ

def sign (b : Bool) : Iso :=
  if b then IsometryEquiv.neg ℂ else IsometryEquiv.refl ℂ

def action (n : ℕ) (m : Move) : Iso :=
  let u : Circle := ⟨root n ^ m.turn, by
    change root n ^ m.turn ∈ Metric.sphere (0:ℂ) 1
    simp [root, norm_pow]⟩
  ((IsometryEquiv.addRight (m.shift : ℂ)).trans (mirror m.flip)).trans
    (rotation u).toIsometryEquiv

theorem action_apply (n : ℕ) (m : Move) (z : ℂ) :
    action n m z = root n ^ m.turn *
      (if m.flip then conj (z + m.shift) else z + m.shift) := by
  cases m with
  | mk t f s => cases f <;> rfl

def mark (n : ℕ) (l : Label) (p : Point) : ℂ :=
  sign l.1 (mirror l.2 ((p.1 : ℂ) + p.2 * root n))

theorem mark_apply (n : ℕ) (l : Label) (p : Point) :
    mark n l p = (if l.1 then (-1 : ℂ) else 1) *
      ((p.1 : ℂ) + p.2 * (if l.2 then conj (root n) else root n)) := by
  rcases l with ⟨s,t⟩
  have hr (z : ℂ) : IsometryEquiv.refl ℂ z = z := rfl
  cases s <;> cases t <;> simp [mark, sign, mirror, hr]

/-- One prototype. Every component is transported by the same action. -/
def piece (n : ℕ) (T : Template) : Set ℂ := ⋃ l, mark n l '' T.E l

def offset (m : Move) (l : Label) : ℝ := if l.1 then -m.shift else m.shift

/-- Translation inside a sector, followed by the order change of the two radii. -/
def coords (m : Move) (l : Label) : Point ≃ₜ Point :=
  (Homeomorph.addRight (offset m l, (0:ℝ))).trans
    (if m.flip = l.2 then Homeomorph.refl Point else Homeomorph.prodComm ℝ ℝ)

theorem coords_apply (m : Move) (l : Label) (p : Point) :
    coords m l p = if m.flip = l.2 then (p.1 + offset m l, p.2)
      else (p.2, p.1 + offset m l) := by
  unfold coords
  split
  · change p + (offset m l, 0) = _
    exact Prod.ext rfl (add_zero _)
  · change Prod.swap (p + (offset m l, 0)) = _
    exact Prod.ext (add_zero _) rfl

def patch (T : Template) (m : Move) (l : Label) : Set Point := coords m l '' T.E l

variable {ι : Type*} {d : ℕ}

/-- The real translations keep each point between the two bounding radii. -/
def Legal (T : Template) (A : ι → Move) : Prop :=
  ∀ i l, patch T (A i) l ⊆ triangle

theorem legal_iff (T : Template) (A : ι → Move) :
    Legal T A ↔ ∀ i l p, p ∈ T.E l →
      0 ≤ p.1 + offset (A i) l ∧ p.1 + offset (A i) l + p.2 ≤ 1 := by
  constructor
  · intro h i l p hp
    have := h i l (mem_image_of_mem _ hp)
    rw [coords_apply] at this
    split at this <;> simp only [triangle, mem_ofPred_eq] at this
    · exact ⟨this.1, this.2.2⟩
    · exact ⟨this.2.1, by rw [add_comm]; exact this.2.2⟩
  · rintro h i l _ ⟨p,hp,rfl⟩
    obtain ⟨h₁,h₂⟩ := h i l p hp
    have hv := (T.inside l hp).2.1
    rw [coords_apply]
    split
    · exact ⟨h₁,hv,h₂⟩
    · exact ⟨hv,h₁,by change p.2 + (p.1 + offset (A i) l) ≤ 1; rwa [add_comm]⟩

/-- Sector numbers in this file refer to the *end* radius. The usual
zero-based sector i therefore corresponds to the residue i + 1. -/
def slot (d : ℕ) (m : Move) (l : Label) : ℕ :=
  m.turn + ((if l.1 then d else 0) + (if m.flip = l.2 then 1 else 0))

theorem slot_injective (hd : 2 ≤ d) (m : Move) {l l' : Label}
    (h : slot d m l ≡ slot d m l' [MOD 2*d]) : l = l' := by
  have h' := Nat.ModEq.add_left_cancel' m.turn h
  rcases l with ⟨s,t⟩
  rcases l' with ⟨s',t'⟩
  have he := h'.eq_of_lt_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega)
  cases hf : m.flip <;> cases s <;> cases t <;> cases s' <;> cases t' <;>
    simp [hf] at he ⊢ <;> omega

theorem slot_exists (hd : 2 ≤ d) (s : ℕ) :
    ∃ i : Fin (2*d), s ≡ i.val + 1 [MOD 2*d] := by
  refine ⟨⟨(s + 2*d - 1) % (2*d), Nat.mod_lt _ (by omega)⟩, ?_⟩
  have h := (Nat.mod_modEq (s + 2*d - 1) (2*d)).add_right 1
  rw [show s + 2*d - 1 + 1 = s + 2*d by omega] at h
  exact (Nat.modEq_add_modulus_iff.mp h).symm

theorem root_half (hd : 2 ≤ d) : root (2*d) ^ d = -1 := by
  have hr := root_primitive (by omega : 0 < 2*d)
  have hs : (root (2*d) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm d 2]; exact hr.pow_eq_one
  refine (sq_eq_one_iff.mp hs).resolve_left ?_
  intro h
  have := hr.pow_inj (by omega : d < 2*d) (by omega : 0 < 2*d)
    (h.trans (pow_zero _).symm)
  omega

theorem chart_motion (hd : 2 ≤ d) (m : Move) (l : Label) (i : Fin (2*d))
    (h : slot d m l ≡ i.val + 1 [MOD 2*d]) (p : Point) :
    action (2*d) m (mark (2*d) l p) =
      secEquiv (by omega : 3 ≤ 2*d) i (coords m l p) := by
  have hpow := pow_eq_pow_of_modEq h (root_primitive (by omega : 0 < 2*d)).pow_eq_one
  have hr := sec_root_ne (2*d)
  have hconj : conj (root (2*d)) = (root (2*d))⁻¹ :=
    (inv_eq_conj (show ‖root (2*d)‖ = 1 from cis_norm _)).symm
  rw [action_apply, mark_apply, secEquiv_apply, coords_apply]
  rcases m with ⟨j,e,s⟩
  rcases l with ⟨a,b⟩
  cases a <;> cases b <;> cases e <;>
    simp only [slot, offset, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      pow_add, pow_zero, pow_one, root_half hd, one_mul, mul_one, mul_neg, neg_mul, map_add, map_mul,
      map_neg, conj_ofReal, conj_conj, ofReal_add, ofReal_neg] at hpow ⊢
  all_goals try rw [← neg_mul] at hpow
  all_goals
    first
    | have he := mul_right_cancel₀ hr hpow
      rw [← he]; ring
    | rw [hconj]
      first | rw [hpow] | rw [neg_eq_iff_eq_neg.mp hpow]
      field_simp
      ring

theorem image_mark (hd : 2 ≤ d) (T : Template) (m : Move) (l : Label) (i : Fin (2*d))
    (h : slot d m l ≡ i.val + 1 [MOD 2*d]) :
    action (2*d) m '' (mark (2*d) l '' T.E l) =
      secEquiv (by omega : 3 ≤ 2*d) i '' patch T m l := by
  rw [patch, image_image, image_image]
  exact congrArg (fun f => f '' T.E l) (funext (chart_motion hd m l i h))

theorem mark_as_iso {n : ℕ} (hn : 3 ≤ n) (l : Label) (S : Set Point) :
    mark n l '' S = (mirror l.2 |>.trans (sign l.1)) ''
      (secEquiv hn ⟨0,by omega⟩ '' S) := by
  rw [image_image]
  simp only [secEquiv_apply, pow_zero, one_mul]
  rfl

theorem mark_region {n : ℕ} (hn : 3 ≤ n) (T : Template) (l : Label) :
    Region (mark n l '' T.E l) := by
  rw [mark_as_iso hn]
  apply Region.image
  obtain ⟨k,V,hV,hE⟩ := T.polygonal l
  rw [hE, image_iUnion]
  apply region_iUnion
  intro j
  apply region_cell
  let e := secEquiv hn ⟨0,by omega⟩
  refine ⟨⟨_, (V j).finite_toSet.image e, e.toLinearMap.image_convexHull _⟩, ?_⟩
  rw [show interior (e '' convexHull ℝ (V j : Set Point)) =
    e '' interior (convexHull ℝ (V j : Set Point)) from
    (e.toHomeomorph.image_interior _).symm]
  exact (hV j).image e

theorem piece_region {n : ℕ} (hn : 3 ≤ n) (T : Template) :
    Region (piece n T) := region_iUnion (mark_region hn T)

theorem patch_closed (T : Template) (m : Move) (l : Label) :
    IsClosed (patch T m l) := by
  apply (coords m l).isClosedMap
  obtain ⟨k,V,_,hE⟩ := T.polygonal l
  rw [hE]
  exact isClosed_iUnion_of_finite (fun j => (V j).finite_toSet.isClosed_convexHull _)

end Poly.Lift
