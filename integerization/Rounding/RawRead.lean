module

public import Rounding.Raw

/-! Reading a finite induced graph with no distances gives exactly the
same code as reading the entire component, at the original radius. -/
@[expose] public section
noncomputable section
namespace Rounding.Atlas
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B C R L i : ℕ}
    {A : Atlas G d B} {x : V} {p : ℕ → Size}
    {t : Labels V E B C} {f : E → ℤ}

theorem raw_active (hl : ∀ u v n, A.ρ u v ≤ n ↔ G.Link u v n)
    (t : Labels V E B C) (f : E → ℤ) (c : A.ball x R)
    (hc : A.ρ x c.val + C * Cover.conflict B L ≤ R) :
    ((A.raw x t f R).patch L).active L i c ↔
      (A.patch x t (fun a => (f a:ℝ)) R).active L i c := by
  let P := A.patch x t (fun a => (f a:ℝ)) R
  let Q := (A.raw x t f R).patch L
  let b : A.ball x R := ⟨x,by change A.ρ x x ≤ R; rw [A.geom.refl]; exact Nat.zero_le _⟩
  have he : Cover.colour B d L P.ρ P.t.temp c = Cover.colour B d L Q.ρ Q.t.temp c := by
    apply Cover.state_near (A.patch_geometry ..) b P.t.temp (δ := Q.ρ) _ C c hc
    intro u v r hu hr
    exact (hl u.val v.val r).trans ((raw_link t f u v r hu).trans (Graph.cutDist_le hr).symm)
  change (∃ j : Fin (Cover.J B d), j.val = i ∧ Cover.colour B d L Q.ρ Q.t.temp c = some j) ↔
    ∃ j : Fin (Cover.J B d), j.val = i ∧ Cover.colour B d L P.ρ P.t.temp c = some j
  rw [he]

theorem raw_read (hl : ∀ u v n, A.ρ u v ≤ n ↔ G.Link u v n)
    (t : Labels V E B C) (f : E → ℤ)
    (hp : ∀ j < i, core B L + (p j).w ≤ outer B L)
    (e : A.induced x R) (hr : A.ρ x (G.src e.val) + View.radius B C L i ≤ R) :
    ((A.raw x t f R).patch L).read L p i e =
      (A.patch x t (fun a => (f a:ℝ)) R).read L p i e := by
  induction i generalizing e with
  | zero => rfl
  | succ i ih =>
    rw [View.radius] at hr
    have hm := hp i (Nat.lt_succ_self _)
    have hi := ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))
    rw [View.Patch.read,View.Patch.read]
    refine Prod.ext (hi e (by omega)) (Prod.ext rfl ?_)
    ext r
    apply exists_congr
    intro c
    by_cases he : A.π c.val (G.src e.val) ∈ box 0 (core B L + (p i).w)
    · have hd : A.ρ (G.src e.val) c.val ≤ View.reach B L := by
        rw [A.geom.symm]
        exact ends_bound hm (.inl ⟨e.val,(A.mem_edges ..).mpr he,rfl⟩)
      have hc := A.geom.tri x (G.src e.val) c.val
      apply and_congr (raw_active hl t f c (by omega))
      apply and_congr_right
      intro _
      apply exists_congr
      intro a
      apply and_congr_right
      intro ha
      have hda : A.ρ c.val (G.src a.val) ≤ View.reach B L :=
        ends_bound hm (.inl ⟨a.val,(A.mem_edges ..).mpr ha,rfl⟩)
      have hca := A.geom.tri x c.val (G.src a.val)
      unfold View.Patch.entry
      rw [hi a (by omega)]
      rfl
    · exact iff_of_false (fun h => he h.2.1) (fun h => he h.2.1)

theorem raw_observe (hl : ∀ u v n, A.ρ u v ≤ n ↔ G.Link u v n)
    (t : Labels V E B C) (f : E → ℤ) (L : ℕ) (p : ℕ → Size)
    (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L) (e : E) :
    (A.raw (G.src e) t f (readRadius d B C L)).observe L p (A.central C L (Cover.J B d) e) =
      A.inspect t L p (fun a => (f a:ℝ)) e := by
  apply raw_read hl t f hp
  change A.ρ (G.src e) (G.src e) + readRadius d B C L ≤ readRadius d B C L
  rw [A.geom.refl,zero_add]

end Rounding.Atlas
