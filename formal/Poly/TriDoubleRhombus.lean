module

public import Poly.TriDoubleCells
public import Poly.TriMacroData

@[expose] public section

/-! Integer rhombi in the 48-fold expansion.  Coordinates in each rhombus
are a row index and an index along the direction of translation. -/

namespace Poly.TriBoard.Double
open Set
variable {L m : ℕ} {b : Bool}

def diamond (L : ℕ) (b : Bool) (h : Fin 3) : Set Point :=
  localTile L b false ∪ shifted (L • Macro.adj h) (localTile L b true)

theorem shifted_diamond (L : ℕ) (b : Bool) (p : Point) (h : Fin 3) :
    shifted (L • p) (diamond L b h) =
      ⋃ v : Bool, tile L b (p + (if v then Macro.adj h else 0),v) := by
  have hu (U : Bool → Set Point) : (⋃ v, U v) = U false ∪ U true := by
    ext x
    simp
  rw [hu]
  simp only [diamond, tile, shifted, image_union, image_image, add_assoc, smul_add,
    Bool.false_eq_true, ite_false, ite_true, add_zero]

private def allowed (h a : Fin 3) : Prop :=
  h = 0 ∧ (a = 0 ∨ a = 1) ∨
  h = 1 ∧ (a = 0 ∨ a = 2) ∨
  h = 2 ∧ (a = 1 ∨ a = 2)

private def coords (L : ℕ) (b : Bool) (h a : Fin 3) (p : Point) : Point :=
  let s := p.1 + p.2 + eps b
  if h = 0 then
    if a = 0 then (p.2,p.1) else (p.1, (L:ℤ)-1-p.2)
  else if h = 1 then
    if a = 0 then (p.2,s) else (s,p.2)
  else
    if a = 1 then (p.1,(L:ℤ)-1-s) else (s,(L:ℤ)-1-p.1)

private def start (L : ℕ) (b : Bool) (h a : Fin 3) (u : ℤ) : Point :=
  if h = 0 then
    if a = 0 then (0,u) else (u,(L:ℤ)-1)
  else if h = 1 then
    if a = 0 then (-u-eps b,u) else (u-eps b,0)
  else
    if a = 1 then (u,(L:ℤ)-1-u-eps b) else ((L:ℤ)-1,u-((L:ℤ)-1)-eps b)

private theorem mem_diamond {h a : Fin 3} (ha : allowed h a) (p : Point) :
    p ∈ diamond L b h ↔
      0 ≤ (coords L b h a p).1 ∧ (coords L b h a p).1 < L ∧
      0 ≤ (coords L b h a p).2 ∧ (coords L b h a p).2 < L := by
  have := eps_bounds b
  rcases ha with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    norm_num [diamond, mem_shifted, localTile, Macro.adj, coords] <;> omega

private theorem coords_start {h a : Fin 3} (ha : allowed h a) (u : ℤ) (k : ℕ) :
    coords L b h a (start L b h a u + k • vec a) = (u,(k:ℤ)) := by
  rcases ha with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    norm_num [coords, start, vec] <;> omega

private theorem coords_inj {h a : Fin 3} (ha : allowed h a) :
    Function.Injective (coords L b h a) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ he
  rcases ha with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    norm_num [coords] at he ⊢ <;> omega

private theorem diamond_cover_aux (hd : 2*m+1 ∣ L) (b : Bool) {h a : Fin 3} (ha : allowed h a) :
    ∃ (G : Type) (_ : Fintype G) (p : G → Piece),
      Cover m (diamond L b h) p ∧ ∀ i c, (p i).ax c = a := by
  refine grid_cover hd a
    (fun i : Fin L => start L b h a i.val) ?_ ?_
  · ext x
    rw [mem_diamond ha]
    constructor
    · rintro ⟨⟨i,k⟩,rfl⟩
      rw [coords_start ha]
      simp
    · rintro ⟨hu,hu',hk,hk'⟩
      let z := coords L b h a x
      refine ⟨(⟨z.1.toNat,by unfold z; omega⟩, ⟨z.2.toNat,by unfold z; omega⟩),
        coords_inj (L := L) (b := b) ha ?_⟩
      rw [coords_start ha]
      apply Prod.ext <;> simp only [z] <;> omega
  · rintro ⟨i,k⟩ ⟨j,l⟩ he
    have hc := congrArg (coords L b h a) he
    rw [coords_start ha,coords_start ha] at hc
    simp only [Prod.mk.injEq, Nat.cast_inj] at hc
    exact Prod.ext (Fin.ext hc.1) (Fin.ext hc.2)

theorem diamond_cover (hd : 2*m+1 ∣ L) (b : Bool) (g : Macro.Pair) :
    ∃ (G : Type) (_ : Fintype G) (p : G → Piece),
      Cover m (diamond L b (Macro.kind g)) p ∧ ∀ i c, (p i).ax c = Macro.axis g :=
  diamond_cover_aux hd b (Macro.legal g)

end Poly.TriBoard.Double
