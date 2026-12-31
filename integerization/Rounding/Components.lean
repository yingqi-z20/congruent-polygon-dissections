module

public import Rounding.RestrictCircuit
public import Rounding.Metric
public import Rounding.Rule

/-! Coordinates on a possibly disconnected graph. Outside the connected
component of their root the coordinate maps are never used. -/

@[expose] public section
noncomputable section
namespace Rounding
open scoped Classical
open Orbit
variable {V E : Type} {G : Graph V E} {d B C L : ℕ}

namespace Orbit

theorem link_component {r : V} (x y : Vert G r) (n : ℕ) :
    G.Link x.val y.val n ↔ (component G r).Link x y n := by
  induction n generalizing x with
  | zero => exact Subtype.ext_iff.symm
  | succ n ih =>
    rw [Graph.Link, Graph.Link]
    refine or_congr Subtype.ext_iff.symm ⟨?_,?_⟩
    · rintro ⟨e,⟨hs,h⟩|⟨hs,h⟩⟩
      · let a : Edge G r := ⟨e,hs.symm ▸ x.property⟩
        exact ⟨a, Or.inl ⟨Subtype.ext hs,(ih ((component G r).dst a)).mp h⟩⟩
      · have hdst : Connected G r (G.dst e) := hs.symm ▸ x.property
        let a : Edge G r := ⟨e,hdst.trans (Connected.edge G e).symm⟩
        exact ⟨a, Or.inr ⟨Subtype.ext hs,(ih ((component G r).src a)).mp h⟩⟩
    · rintro ⟨a,⟨hs,h⟩|⟨hs,h⟩⟩
      · exact ⟨a.val,Or.inl ⟨congrArg Subtype.val hs,(ih _).mpr h⟩⟩
      · exact ⟨a.val,Or.inr ⟨congrArg Subtype.val hs,(ih _).mpr h⟩⟩

theorem Connected.iff_left {r s : V} (h : Connected G r s) (x : V) :
    Connected G r x ↔ Connected G s x := ⟨h.symm.trans,h.trans⟩

def rebaseIso {r s : V} (h : Connected G r s) : Iso (component G r) (component G s) where
  vertex := Equiv.subtypeEquiv (Equiv.refl V) h.iff_left
  edge := Equiv.subtypeEquiv (Equiv.refl E) (fun e => h.iff_left (G.src e))
  src _ := rfl
  dst _ := rfl

end Orbit

/-- Common bounds allow different coordinate choices at different roots.
Stars and fibres list exactly the elements specified by their membership laws. -/
structure Coordinates (G : Graph V E) (d B : ℕ) where
  pos : 1 ≤ B
  π : V → V → Grid d
  origin : ∀ c, π c c = 0
  onto : ∀ c z, ∃ x, Connected G c x ∧ π c x = z
  span : ∀ c e, Connected G c (G.src e) → π c (G.dst e) ∈ box (π c (G.src e)) B
  short : ∀ c x y, Connected G c x → Connected G c y →
    π c y ∈ box (π c x) 1 → G.Link x y B
  fiber : V → Grid d → Finset V
  mem_fiber : ∀ c z x, x ∈ fiber c z ↔ Connected G c x ∧ π c x = z
  fiber_card : ∀ c z, (fiber c z).card ≤ B
  star : V → Finset E
  mem_star : ∀ x e, e ∈ star x ↔ G.src e = x ∨ G.dst e = x
  degree : ∀ x, (star x).card ≤ B

namespace Coordinates

theorem subtype_le {α : Type} (s : Finset α) (p : α → Prop) :
    (s.subtype p).card ≤ s.card :=
  Finset.card_le_card_of_injOn Subtype.val (fun _ hx => Finset.mem_subtype.mp hx)
    (fun _ _ _ _ h => Subtype.ext h)

variable (X : Coordinates G d B)

def charts (r : V) : Charts (component G r) d B where
  pos := X.pos
  π c x := X.π c.val x.val
  origin c := X.origin c.val
  onto c z := by
    obtain ⟨x,hx,he⟩ := X.onto c.val z
    exact ⟨⟨x,c.property.trans hx⟩,he⟩
  span c e := X.span _ _ (c.property.symm.trans e.property)
  short c x y h := (link_component x y _).mp
    (X.short _ _ _ (c.property.symm.trans x.property) (c.property.symm.trans y.property) h)
  fiber c z := (X.fiber c.val z).subtype (Connected G r)
  mem_fiber c z x := by
    rw [Finset.mem_subtype,X.mem_fiber,and_iff_right (c.property.symm.trans x.property)]
  fiber_card c z := (subtype_le ..).trans (X.fiber_card _ _)
  star x := (X.star x.val).subtype (fun e => Connected G r (G.src e))
  mem_star x e := by
    rw [Finset.mem_subtype,X.mem_star,Subtype.ext_iff,Subtype.ext_iff]
    rfl
  degree x := (subtype_le ..).trans (X.degree _)

def labels (G : Graph V E) (t : Labels V E B C) (r : V) : Labels (Vert G r) (Edge G r) B C :=
  ⟨fun x => t.temp x.val,fun e => t.port e.val⟩

structure Proper (G : Graph V E) (t : Labels V E B C) (L : ℕ) : Prop where
  paint : ∀ x y, G.Link x y (Cover.conflict B L) → t.temp x = t.temp y → x = y
  ports : ∀ e e', G.src e = G.src e' → t.port e = t.port e' → e = e'

theorem proper {t : Labels V E B C} (ht : Proper G t L) (r : V) :
    (X.charts r).atlas.Proper (labels G t r) L where
  paint x y hd he := Subtype.ext <| ht.paint _ _
    ((link_component x y _).mpr (((X.charts r).le_iff_link ..).mp hd)) he
  ports _ _ hs hp := Subtype.ext <| ht.ports _ _ (congrArg Subtype.val hs) hp

end Coordinates
end Rounding
