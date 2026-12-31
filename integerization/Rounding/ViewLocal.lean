module

public import Rounding.ViewBall
public import Rounding.Separation

@[expose] public section

/-! The radius bound is uniform over all graphs and all allowed widths.
The full recursion can be run entirely on the induced patch. -/

noncomputable section
namespace Rounding.Atlas
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B C L R i m : ℕ}
  {A : Atlas G d B} {t : Labels V E B C} {f : E → ℝ}
  {p : ℕ → Size} {x : V} {e : A.induced x R}

private theorem centre_room {c : V}
    (hm : m ≤ outer B L) (he : e.val ∈ A.edges c m)
    (hr : A.ρ x (G.src e.val) + View.radius B C L (i+1) ≤ R) :
    A.ρ x c + View.reach B L + View.radius B C L i + C * Cover.conflict B L ≤ R := by
  have hd : A.ρ (G.src e.val) c ≤ View.reach B L := by
    rw [A.geom.symm]
    exact ends_bound hm (.inl ⟨e.val, he, rfl⟩)
  have ht := A.geom.tri x (G.src e.val) c
  rw [View.radius] at hr
  omega

private theorem next_room {c : V} {a : E}
    (hm : m ≤ outer B L) (ha : a ∈ A.edges c m)
    (hr : A.ρ x c + View.reach B L + View.radius B C L i + C * Cover.conflict B L ≤ R) :
    a ∈ A.induced x R ∧ A.ρ x (G.src a) + View.radius B C L i ≤ R := by
  have hs : A.ρ c (G.src a) ≤ View.reach B L := ends_bound hm (.inl ⟨a, ha, rfl⟩)
  have hd : A.ρ c (G.dst a) ≤ View.reach B L := ends_bound hm (.inr ⟨a, ha, rfl⟩)
  have hs' := A.geom.tri x c (G.src a)
  have hd' := A.geom.tri x c (G.dst a)
  exact ⟨⟨by omega, by omega⟩, by omega⟩

private theorem read_entry (a : A.induced x R) (c : A.ball x R)
    (h : (A.patch x t f R).read L p i a = A.view t L p f i a.val) :
    (A.patch x t f R).entry ((A.patch x t f R).read L p i) c a =
      A.viewEntry t (A.view t L p f i) c.val a.val := by
  unfold View.Patch.entry viewEntry
  rw [h]
  rfl

private theorem read_scene
    (hm : core B L + (p i).w ≤ outer B L)
    (hr : A.ρ x (G.src e.val) + View.radius B C L (i+1) ≤ R)
    (h : ∀ a : A.induced x R, A.ρ x (G.src a.val) + View.radius B C L i ≤ R →
      (A.patch x t f R).read L p i a = A.view t L p f i a.val) :
    (A.patch x t f R).scene L i (p i) ((A.patch x t f R).read L p i) e =
      A.scene t L i (p i) (A.view t L p f i) e.val := by
  ext r
  constructor
  · rintro ⟨c, hc, he, a, ha, rfl⟩
    have he' := (A.mem_edges c.val (core B L + (p i).w) e.val).mpr he
    have ha' := (A.mem_edges c.val (core B L + (p i).w) a.val).mpr ha
    have hb := centre_room hm he' hr
    have ht := (A.patch_active x t f i c (L := L) (by omega)).mp hc
    have hi := h a (next_room hm ha' hb).2
    exact ⟨c.val, ht, he', a.val, ha', (read_entry a c hi).symm⟩
  · rintro ⟨c, hc, he, a, ha, rfl⟩
    have hb := centre_room hm he hr
    let c' : A.ball x R := ⟨c, by change A.ρ x c ≤ R; omega⟩
    have ht := (A.patch_active x t f i c' (L := L)
      (by change A.ρ x c + C * Cover.conflict B L ≤ R; omega)).mpr hc
    obtain ⟨ha', hd⟩ := next_room hm ha hb
    let a' : A.induced x R := ⟨a, ha'⟩
    exact ⟨c', ht, (A.mem_edges ..).mp he, a', (A.mem_edges ..).mp ha,
      read_entry a' c' (h a' hd)⟩

/-- The computation at an edge agrees with the one using only a patch
whose boundary leaves enough room for the remaining recursion. -/
theorem read_patch (hp : ∀ j < i, core B L + (p j).w ≤ outer B L)
    (hr : A.ρ x (G.src e.val) + View.radius B C L i ≤ R) :
    (A.patch x t f R).read L p i e = A.view t L p f i e.val := by
  induction i generalizing e with
  | zero => rfl
  | succ i ih =>
    have hi := fun a => ih (e := a) (fun j hj => hp j (Nat.lt_succ_of_lt hj))
    rw [View.Patch.read, view]
    exact Prod.ext (hi e (by rw [View.radius] at hr; omega))
      (Prod.ext rfl (read_scene (hp _ (Nat.lt_succ_self _)) hr hi))

/-- The distinguished edge always belongs to the neighbourhood queried at
its source, even for the initial round. -/
def central (A : Atlas G d B) (C L i : ℕ) (a : E) :
    A.induced (G.src a) (View.radius B C L i) :=
  ⟨a, by rw [A.geom.refl]; exact Nat.zero_le _, (A.hop a).trans (View.radius_pos ..)⟩

theorem view_local (A : Atlas G d B) (t : Labels V E B C)
    (hp : ∀ j < i, core B L + (p j).w ≤ outer B L) (f : E → ℝ) (a : E) :
    A.view t L p f i a =
      (A.patch (G.src a) t f (View.radius B C L i)).read L p i (A.central C L i a) := by
  symm
  apply read_patch hp
  change A.ρ (G.src a) (G.src a) + View.radius B C L i ≤ View.radius B C L i
  rw [A.geom.refl, zero_add]

end Rounding.Atlas
