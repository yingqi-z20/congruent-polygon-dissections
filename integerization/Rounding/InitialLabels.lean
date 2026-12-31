module

public import Rounding.Components

/-! A palette independent of the number of components. The rule itself
allows any suitable labels, including those supplied by the geometry. -/
@[expose] public section
noncomputable section
namespace Rounding.Coordinates
open Orbit
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B : ℕ}

private def block (G : Graph V E) (x : V) : Set V := {r | Connected G r x}
private theorem inhabited_block (G : Graph V E) (x : V) : (block G x).Nonempty :=
  ⟨x,.refl G x⟩
private def base (G : Graph V E) (x : V) := (inhabited_block G x).some
private theorem base_mem (G : Graph V E) (x : V) : Connected G (base G x) x :=
  (inhabited_block G x).some_mem
private theorem base_eq {x y : V} (h : Connected G x y) : base G x = base G y := by
  have hs : block G x = block G y := Set.ext fun _ =>
    ⟨fun k => Connected.trans k h, fun k => Connected.trans k h.symm⟩
  have aux : ∀ (s t : Set V) (a : s.Nonempty) (b : t.Nonempty), s = t → a.some = b.some := by
    rintro _ _ a b rfl
    rfl
  exact aux _ _ _ _ hs

variable (X : Coordinates G d B)

private def paint (D : ℕ) (r x : V) (h : Connected G r x) : Fin (B * (B*D+1)^d) :=
  (X.charts r).atlas.temp ⟨r,.refl G _⟩ D ⟨x,h⟩

private theorem paint_sep {D : ℕ} {r s x y : V} (hx : Connected G r x) (hy : Connected G s y)
    (he : r = s) (hd : G.Link x y D) (hc : X.paint D r x hx = X.paint D s y hy) :
    x = y := by
  subst s
  let a : Vert G r := ⟨x,hx⟩
  let b : Vert G r := ⟨y,hy⟩
  have hl := ((X.charts r).le_iff_link a b D).mpr ((link_component a b D).mp hd)
  exact congrArg Subtype.val ((X.charts r).atlas.temp_inj _ _ a b hl hc)

include X in
/-- The finite initial colouring and port assignment are always available.
No global choice of component representatives enters the table lookup. -/
theorem exists_labels (L : ℕ) :
    ∃ t : Labels V E B (B * (B*Cover.conflict B L+1)^d), Proper G t L := by
  let t : Labels V E B (B * (B*Cover.conflict B L+1)^d) :=
    ⟨fun x => X.paint _ _ x (base_mem G x), fun e =>
      Atlas.Label.number (X.star (G.src e)) (X.degree _) e ((X.mem_star ..).mpr (.inl rfl))⟩
  refine ⟨t,?_,?_⟩
  · intro x y hd hc
    exact X.paint_sep _ _ (base_eq ⟨_,hd⟩) hd hc
  · intro e a he hc
    exact Atlas.Label.number_inj (hs := X.degree _) (ht := X.degree _) (congrArg X.star he) hc

end Rounding.Coordinates
