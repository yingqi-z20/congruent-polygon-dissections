module

public import Rounding.ViewLocal

@[expose] public section

/-! Isomorphism of patches does not require exact distances. Only the
blocking and separation comparisons at the two chosen radii are used. -/

noncomputable section
namespace Rounding.View.Patch
open scoped Classical
variable {V E V' E' X : Type} {d B C L : ℕ}
  {P : Patch V E d B C} {Q : Patch V' E' d B C}

structure Iso (P : Patch V E d B C) (Q : Patch V' E' d B C) (L : ℕ) where
  vert : V ≃ V'
  edge : E ≃ E'
  src : ∀ e, vert (P.G.src e) = Q.G.src (edge e)
  dst : ∀ e, vert (P.G.dst e) = Q.G.dst (edge e)
  temp : ∀ x, P.t.temp x = Q.t.temp (vert x)
  port : ∀ e, P.t.port e = Q.t.port (edge e)
  initial : ∀ e, P.f e = Q.f (edge e)
  chart : ∀ x y, P.π x y = Q.π (vert x) (vert y)
  tests : ∀ x y r, r = L ∨ r = Cover.conflict B L →
    (P.ρ x y ≤ r ↔ Q.ρ (vert x) (vert y) ≤ r)

namespace Iso
variable (u : P.Iso Q L)

def symm : Q.Iso P L where
  vert := u.vert.symm
  edge := u.edge.symm
  src e := by simp only [← u.vert.apply_eq_iff_eq, Equiv.apply_symm_apply, u.src]
  dst e := by simp only [← u.vert.apply_eq_iff_eq, Equiv.apply_symm_apply, u.dst]
  temp x := by rw [u.temp, Equiv.apply_symm_apply]
  port e := by rw [u.port, Equiv.apply_symm_apply]
  initial e := by rw [u.initial, Equiv.apply_symm_apply]
  chart x y := by rw [u.chart, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  tests x y r hr := by rw [u.tests _ _ r hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem state (k : ℕ) (x : V) :
    Cover.state B d L P.ρ P.t.temp k x = Cover.state B d L Q.ρ Q.t.temp k (u.vert x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Cover.state, Cover.state, u.temp, ih x]
    by_cases hk : (Q.t.temp (u.vert x)).val = k
    · rw [ite_eq_left hk, ite_eq_left hk]
      apply Cover.offer_congr
      intro j r hr
      constructor
      · rintro ⟨y, hy, hd⟩
        exact ⟨u.vert y, (ih y).symm.trans hy, (u.tests _ _ _ hr).mp hd⟩
      · rintro ⟨y', hy, hd⟩
        obtain ⟨y, rfl⟩ := u.vert.surjective y'
        exact ⟨y, (ih y).trans hy, (u.tests _ _ _ hr).mpr hd⟩
    · rw [ite_eq_right hk, ite_eq_right hk]

theorem active_iff (i : ℕ) (c : V) : P.active L i c ↔ Q.active L i (u.vert c) := by
  unfold active Cover.colour
  rw [u.state]

theorem edge_eq (e : E) : P.t.edge P.G e = Q.t.edge Q.G (u.edge e) := by
  simp only [Labels.edge, u.temp, u.src, u.port]

theorem scene_eq {v : E → X} {w : E' → X} (h : ∀ a, v a = w (u.edge a))
    (i : ℕ) (p : Size) (e : E) : P.scene L i p v e = Q.scene L i p w (u.edge e) := by
  have hentry (c : V) (a : E) : P.entry v c a = Q.entry w (u.vert c) (u.edge a) := by
    simp only [entry, u.temp, u.edge_eq, u.chart, u.src, u.dst, h]
  have hsrc (c : V) (a : E) : P.π c (P.G.src a) = Q.π (u.vert c) (Q.G.src (u.edge a)) :=
    (u.chart ..).trans (congrArg (Q.π (u.vert c)) (u.src a))
  ext r
  constructor
  · rintro ⟨c, hc, he, a, ha, rfl⟩
    rw [hsrc] at he ha
    exact ⟨u.vert c, (u.active_iff i c).mp hc, he, u.edge a, ha, (hentry ..).symm⟩
  · rintro ⟨c', hc, he, a', ha, rfl⟩
    obtain ⟨c, rfl⟩ := u.vert.surjective c'
    obtain ⟨a, rfl⟩ := u.edge.surjective a'
    rw [← hsrc] at he ha
    exact ⟨c, (u.active_iff i c).mpr hc, he, a, ha, hentry ..⟩

theorem read_eq (p : ℕ → Size) (i : ℕ) (e : E) :
    P.read L p i e = Q.read L p i (u.edge e) := by
  induction i generalizing e with
  | zero => exact u.initial e
  | succ i ih =>
    rw [read, read]
    exact Prod.ext (ih e) (Prod.ext (u.edge_eq e) (u.scene_eq ih i (p i) e))

end Iso
end Rounding.View.Patch
