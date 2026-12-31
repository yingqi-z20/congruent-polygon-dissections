module

public import Rounding.WholeGraph

/-! Evaluation from a finite labelled graph, without distances among
the inputs. Only bounded path tests in the given graph are performed. -/
@[expose] public section
noncomputable section
namespace Rounding
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B C D R L : ℕ}

namespace Graph

def cutDist (G : Graph V E) (D : ℕ) (x y : V) : ℕ :=
  if h : G.Link x y D then
    Nat.find (show ∃ n, n ≤ D ∧ G.Link x y n from ⟨D,le_rfl,h⟩)
  else D+1

theorem cutDist_le {x y : V} {n : ℕ} (hn : n ≤ D) :
    G.cutDist D x y ≤ n ↔ G.Link x y n := by
  unfold cutDist
  split
  · rename_i h
    let t : ∃ m, m ≤ D ∧ G.Link x y m := ⟨D,le_rfl,h⟩
    exact ⟨fun hle => (Nat.find_spec t).2.mono hle,fun hl => Nat.find_min' t ⟨hn,hl⟩⟩
  · rename_i h
    exact iff_of_false (by omega) (fun h' => h (Link.mono h' hn))

end Graph

namespace View

/-- Raw labelled incidence data. The types supplied to this evaluator in
the locality theorem are the vertices and edges of one finite induced ball. -/
structure Raw (V E : Type) (d B C : ℕ) where
  G : Graph V E
  π : V → V → Grid d
  t : Labels V E B C
  f : E → ℤ

def Raw.patch (P : Raw V E d B C) (L : ℕ) : Patch V E d B C :=
  ⟨P.G,P.G.cutDist (Cover.conflict B L),P.π,P.t,fun e => (P.f e:ℝ)⟩

def Raw.observe (P : Raw V E d B C) (L : ℕ) (p : ℕ → Size) (e : E) : Code d B C :=
  (P.patch L).read L p (Cover.J B d) e

end View

namespace Cover

/-- Greedy colouring agrees at every vertex with enough room for the
remaining rounds. The second distance need only pass the queried tests. -/
theorem state_near {ρ δ : V → V → ℕ} {π : V → V → Grid d} (h : Geometry ρ π B)
    (x : V) (t : V → Fin C)
    (ht : ∀ u v r, ρ x u + r ≤ R → r ≤ conflict B L → (ρ u v ≤ r ↔ δ u v ≤ r))
    (i : ℕ) (c : V) (hc : ρ x c + i * conflict B L ≤ R) :
    state B d L ρ t i c = state B d L δ t i c := by
  have hL : L ≤ conflict B L := by
    have hb : 0 < B := h.pos
    exact Nat.le_mul_of_pos_left _ (by positivity)
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    rw [Nat.succ_mul] at hc
    rw [state,state,ih c (by omega)]
    split
    · apply offer_congr
      intro j r hr
      have hle : r ≤ conflict B L := by rcases hr with rfl|rfl <;> omega
      apply exists_congr
      intro v
      rw [← ht c v r (by omega) hle]
      by_cases hv : ρ c v ≤ r
      · have := h.tri x c v
        rw [ih v (by omega)]
      · simp [hv]
    · rfl

end Cover

namespace Atlas
variable {A : Atlas G d B} {t : Labels V E B C} {f : E → ℤ} {x : V}

def raw (A : Atlas G d B) (x : V) (t : Labels V E B C) (f : E → ℤ) (R : ℕ) :
    View.Raw (A.ball x R) (A.induced x R) d B C where
  G := ⟨fun a => ⟨G.src a.val,a.property.1⟩,fun a => ⟨G.dst a.val,a.property.2⟩⟩
  π c v := A.π c.val v.val
  t := ⟨fun v => t.temp v.val, fun a => t.port a.val⟩
  f a := f a.val

/-- A path of length n from a vertex with n units of space cannot
leave the ball. The converse is given by forgetting subtype proofs. -/
theorem raw_link (t : Labels V E B C) (f : E → ℤ) (u v : A.ball x R) (n : ℕ)
    (hu : A.ρ x u.val + n ≤ R) :
    G.Link u.val v.val n ↔ (A.raw x t f R).G.Link u v n := by
  induction n generalizing u with
  | zero => exact Subtype.ext_iff.symm
  | succ n ih =>
    rw [Graph.Link,Graph.Link]
    refine or_congr Subtype.ext_iff.symm ?_
    have h₁ (a : E) (ha : G.src a = u.val) : A.ρ x (G.dst a) + n ≤ R := by
      have h := A.geom.tri x (G.src a) (G.dst a)
      rw [ha] at h
      have hh := A.hop a
      rw [ha] at hh
      omega
    have h₂ (a : E) (ha : G.dst a = u.val) : A.ρ x (G.src a) + n ≤ R := by
      have h := A.geom.tri x (G.dst a) (G.src a)
      rw [ha] at h
      have hh := A.hop a
      rw [A.geom.symm,ha] at hh
      omega
    constructor
    · rintro ⟨a,⟨ha,h⟩|⟨ha,h⟩⟩
      · have hd := h₁ a ha
        let e : A.induced x R := ⟨a,ha.symm ▸ u.property,by omega⟩
        exact ⟨e,Or.inl ⟨Subtype.ext ha,(ih ((A.raw x t f R).G.dst e) hd).mp h⟩⟩
      · have hd := h₂ a ha
        let e : A.induced x R := ⟨a,by omega,ha.symm ▸ u.property⟩
        exact ⟨e,Or.inr ⟨Subtype.ext ha,(ih ((A.raw x t f R).G.src e) hd).mp h⟩⟩
    · rintro ⟨a,⟨ha,h⟩|⟨ha,h⟩⟩
      · have he : G.src a.val = u.val := congrArg Subtype.val ha
        exact ⟨a.val,Or.inl ⟨he,(ih _ (h₁ a.val he)).mpr h⟩⟩
      · have he : G.dst a.val = u.val := congrArg Subtype.val ha
        exact ⟨a.val,Or.inr ⟨he,(ih _ (h₂ a.val he)).mpr h⟩⟩

end Atlas
end Rounding
