module

public import Poly.Basic

@[expose] public section

/-! The common indexing of both the three-cell and five-cell constructions. -/

namespace Poly.Boards

/-- Coordinates in the lower (`false`) and upper (`true`) boards. -/
structure Key where
  upper : Bool
  x : ℤ
  y : ℤ
  deriving DecidableEq

/-- The lower board has size m, the upper board has size m-1. -/
def Key.Fits (q : Key) (m : ℕ) : Prop :=
  0 ≤ q.x ∧ 0 ≤ q.y ∧ q.x + q.y < if q.upper then (m : ℤ) - 1 else (m : ℤ)

instance (q : Key) (m : ℕ) : Decidable (q.Fits m) := by unfold Key.Fits; infer_instance

variable {m : ℕ} {G R : Type} {key : G → R → Key}

/-- A group and a role within it specify one cell on one board. -/
structure Packed (m : ℕ) (key : G → R → Key) : Prop where
  fits : ∀ g r, (key g r).Fits m
  exact_cover : ∀ q : Key, q.Fits m ↔ ∃! p : G × R, key p.1 p.2 = q

theorem Packed.inj (h : Packed m key) {g g' : G} {r r' : R}
    (he : key g r = key g' r') : g = g' ∧ r = r' := by
  have hp := (h.exact_cover _).mp (h.fits g' r')
  have : (g,r) = (g',r') := hp.unique he rfl
  exact Prod.mk.inj this

/-- Successive diagonals, with the upper board placed after the lower one. -/
def Key.index (q : Key) (m : ℕ) : ℕ :=
  let s := (q.x + q.y).toNat
  s*(s+1)/2 + q.x.toNat + (if q.upper then m*(m+1)/2 else 0)

/-- Finite right-inverse checks suffice because every legal coordinate
is a natural number less than m. -/
theorem lookup_key (lookup : Key → G × R)
    (hr : ∀ (b : Bool) (i j : Fin m),
      let q : Key := ⟨b, i.val, j.val⟩
      q.Fits m → key (lookup q).1 (lookup q).2 = q)
    {q : Key} (h : q.Fits m) : key (lookup q).1 (lookup q).2 = q := by
  rcases q with ⟨b, i, j⟩
  simp only [Key.Fits] at h
  let x : Fin m := ⟨i.toNat, by split at h <;> omega⟩
  let y : Fin m := ⟨j.toNat, by split at h <;> omega⟩
  have e : Key.mk b i j = Key.mk b x.val y.val := by
    simp [x, y, Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.1]
  rw [e]
  apply hr b x y
  rw [← e]
  exact h

/-- Both directions of a small table lookup are checked. In particular,
neither the indexing formula nor any external generator needs to be trusted. -/
theorem Packed.ofInverse (lookup : Key → G × R)
    (hl : ∀ g r, (key g r).Fits m ∧ lookup (key g r) = (g,r))
    (hr : ∀ (b : Bool) (i j : Fin m),
      let q : Key := ⟨b, i.val, j.val⟩
      q.Fits m → key (lookup q).1 (lookup q).2 = q) : Packed m key := by
  refine ⟨fun g r => (hl g r).1, fun q => ?_⟩
  constructor
  · intro h
    refine ⟨lookup q, lookup_key lookup hr h, ?_⟩
    rintro ⟨g, r⟩ hqr
    rw [← hqr]
    exact (hl g r).2.symm
  · rintro ⟨⟨g, r⟩, rfl, _⟩
    exact (hl g r).1

end Poly.Boards
