module

public import Rounding.ViewBasic

@[expose] public section

/-! Evaluating a view on a finite induced labelled neighbourhood.
The evaluator takes raw graph data, coordinates and distances. It needs
neither an atlas certificate nor the behaviour outside the neighbourhood. -/

noncomputable section
namespace Rounding
open scoped Classical

namespace View

/-- Raw data for evaluating the rule. Subgraphs need not have surjective
charts, packing witnesses, or a feasible flow. -/
structure Patch (V E : Type) (d B C : ℕ) where
  G : Graph V E
  ρ : V → V → ℕ
  π : V → V → Grid d
  t : Labels V E B C
  f : E → ℝ

namespace Patch
variable {V E X : Type} {d B C : ℕ} (P : Patch V E d B C)

def active (L i : ℕ) (c : V) : Prop :=
  ∃ j : Fin (Cover.J B d), j.val = i ∧ Cover.colour B d L P.ρ P.t.temp c = some j

def entry (v : E → X) (c : V) (a : E) : Entry d B C X :=
  (P.t.temp c, P.t.edge P.G a, P.t.temp (P.G.dst a), P.π c (P.G.src a), P.π c (P.G.dst a), v a)

def scene (L i : ℕ) (p : Size) (v : E → X) (e : E) : Set (Entry d B C X) :=
  {r | ∃ c, P.active L i c ∧ P.π c (P.G.src e) ∈ box 0 (core B L + p.w) ∧
    ∃ a, P.π c (P.G.src a) ∈ box 0 (core B L + p.w) ∧ P.entry v c a = r}

def read (L : ℕ) (p : ℕ → Size) : (i : ℕ) → E → View d B C i
  | 0 => P.f
  | i+1 => fun e => (read L p i e, P.t.edge P.G e, P.scene L i (p i) (read L p i) e)

end Patch

def reach (B L : ℕ) := B * (outer B L + 1) + 1

/-- A vertex for the centre and a second step for an arbitrary window edge,
plus the neighbourhood used by all temporary colour classes. -/
def radius (B C L : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => radius B C L i + 2 * reach B L + C * Cover.conflict B L

theorem radius_pos (B C L i : ℕ) : 1 ≤ radius B C L i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [radius]; omega

end View

namespace Atlas
variable {V E : Type} {G : Graph V E} {d B C L R : ℕ}
  (A : Atlas G d B) (x : V)

/-- The vertex ball with its original distances. -/
def ball (R : ℕ) : Set V := {v | A.ρ x v ≤ R}

/-- The edge set induced on this ball includes every parallel edge separately. -/
def induced (R : ℕ) : Set E := {a | A.ρ x (G.src a) ≤ R ∧ A.ρ x (G.dst a) ≤ R}

def patch (t : Labels V E B C) (f : E → ℝ) (R : ℕ) :
    View.Patch (A.ball x R) (A.induced x R) d B C where
  G := ⟨fun a => ⟨G.src a.val, a.property.1⟩, fun a => ⟨G.dst a.val, a.property.2⟩⟩
  ρ u v := A.ρ u.val v.val
  π c v := A.π c.val v.val
  t := ⟨fun v => t.temp v.val, fun a => t.port a.val⟩
  f a := f a.val

theorem ball_box {v : V} (hv : v ∈ A.ball x R) : A.π x v ∈ box 0 (B*R) := by
  have hu := A.geom.upper x x v
  rw [A.geom.origin, mem_box] at hu
  exact mem_box.mpr fun j => (hu j).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left B hv))

theorem ball_finite (R : ℕ) : (A.ball x R).Finite := by
  refine (A.verts x (B*R)).finite_toSet.subset ?_
  intro a ha
  exact (A.mem_verts ..).mpr (A.ball_box x ha)

theorem induced_finite (R : ℕ) : (A.induced x R).Finite := by
  refine (A.edges x (B*R)).finite_toSet.subset ?_
  intro a ha
  exact (A.mem_edges ..).mpr (A.ball_box x ha.1)

theorem patch_geometry (t : Labels V E B C) (f : E → ℝ) (R : ℕ) :
    Cover.Geometry (A.patch x t f R).ρ (A.patch x t f R).π B :=
  ⟨A.geom.pos, fun u => A.geom.refl u.val, fun u v => A.geom.symm u.val v.val,
    fun u v w => A.geom.tri u.val v.val w.val, fun c => A.geom.origin c.val,
    fun c u v => A.geom.upper c.val u.val v.val, fun c u v => A.geom.lower c.val u.val v.val⟩

theorem patch_active (t : Labels V E B C) (f : E → ℝ) (i : ℕ) (c : A.ball x R)
    (hc : A.ρ x c.val + C * Cover.conflict B L ≤ R) :
    (A.patch x t f R).active L i c ↔ A.active t L i c.val := by
  let P := A.patch x t f R
  let r := C * Cover.conflict B L
  let e : {u // P.ρ c u ≤ r} ≃ {v // A.ρ c.val v ≤ r} :=
    { toFun := fun u => ⟨u.val.val, u.property⟩
      invFun := fun v => ⟨⟨v.val, (A.geom.tri _ c.val _).trans
        ((Nat.add_le_add_left v.property _).trans hc)⟩, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Cover.local_eq (A.patch_geometry x t f R) A.geom (t := P.t.temp)
    (t' := t.temp) L c c.val e rfl (fun _ => rfl) (fun _ _ => rfl)
  unfold View.Patch.active active
  rw [h]

end Atlas
end Rounding
