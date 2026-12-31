module

public import Rounding.CoverBasic

@[expose] public section

/-! Core coverage, mutual isolation of enlarged boxes and finiteness of all bounded queries. -/

noncomputable section
namespace Rounding.Cover
open scoped Classical

variable {V : Type} {A B d L : ℕ}
  {ρ : V → V → ℕ} {π : V → V → Grid d} {t : V → Fin A}

namespace Geometry

variable (g : Geometry ρ π B)
include g

theorem scale (hL : B ≤ L) : L ≤ B^2*L ∧ B ≤ B^2*L := by
  have hb : 0 < B := g.pos
  have h := Nat.le_mul_of_pos_left L (show 0 < B^2 by positivity)
  exact ⟨h,hL.trans h⟩

theorem le_conflict (hL : B ≤ L) : L ≤ conflict B L := by
  rw [conflict,mul_assoc]
  exact (g.scale hL).1.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem core (hL : B ≤ L) {c x y : V} (hx : ρ x c ≤ L) (he : ρ x y ≤ 1) :
    π c x ∈ box 0 (2*B*L) ∧ π c y ∈ box 0 (2*B*L) := by
  have h₀ : 1 ≤ L := g.pos.trans hL
  rw [g.symm] at hx
  have h (z : V) (hz : ρ c z ≤ 2*L) : π c z ∈ box 0 (2*B*L) := by
    have hu := g.upper c c z
    rw [g.origin,mem_box] at hu
    apply mem_box.mpr
    intro i
    refine (hu i).trans (Int.ofNat_le.mpr ?_)
    rw [mul_comm 2 B, mul_assoc]
    exact Nat.mul_le_mul_left _ hz
  exact ⟨h x (by omega),h y ((g.tri _ x _).trans (by omega))⟩

theorem expanded {c x : V} (hx : π c x ∈ box 0 (4*B*L)) :
    ρ c x ≤ B * (4*B*L+1) :=
  g.lower c c x _ (by rwa [g.origin])

theorem apart (hL : B ≤ L) {c c' x y : V} (h : conflict B L < ρ c c')
    (hx : π c x ∈ box 0 (4*B*L)) (hy : π c' y ∈ box 0 (4*B*L)) : 1 < ρ x y := by
  have ha := g.expanded hx
  have hb := g.expanded hy
  rw [g.symm] at hb
  have hc := (g.scale hL).2
  have hp := g.pos
  by_contra! he
  apply Nat.not_le_of_gt h
  unfold conflict
  linarith [g.tri c x c', g.tri x y c']

theorem labelled_injective (hL : B ≤ L) (ht : Initial ρ t B L) (c : V) :
    Function.Injective fun x => (π c x,t x) := by
  intro x y he
  have hp : π c x = π c y := congrArg Prod.fst he
  have hd := g.lower c x y 0 (by simp [hp])
  rw [zero_add,mul_one] at hd
  exact ht x y (hd.trans (hL.trans (g.le_conflict hL))) (congrArg Prod.snd he)

/-- The temporary labels already force every fibre to be finite. -/
theorem finite (hL : B ≤ L) (ht : Initial ρ t B L) (c : V) (r : ℕ) :
    {x | π c x ∈ box 0 r}.Finite := by
  refine Set.Finite.of_injOn (f := fun x => (π c x,t x)) ?_ ?_
    ((box (0 : Grid d) r).product (Finset.univ : Finset (Fin A))).finite_toSet
  · intro x hx
    exact Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩
  · exact (g.labelled_injective hL ht c).injOn

theorem ball_finite (hL : B ≤ L) (ht : Initial ρ t B L) (c : V) (r : ℕ) :
    {x | ρ c x ≤ r}.Finite := by
  refine (g.finite hL ht c (B*r)).subset ?_
  intro x hx
  have hu := g.upper c c x
  rw [g.origin,mem_box] at hu
  exact mem_box.mpr fun i => (hu i).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left B hx))

/-- Uniform size of the finite neighbourhood queried by a local rule. -/
theorem ball_bound (hL : B ≤ L) (ht : Initial ρ t B L) (c : V) (r : ℕ) :
    (g.ball_finite hL ht c r).toFinset.card ≤ (2*(B*r)+1)^d * A := by
  let s := box (0 : Grid d) (B*r) ×ˢ (Finset.univ : Finset (Fin A))
  have hs : s.card = (2*(B*r)+1)^d * A := by
    simp only [s,Finset.card_product, card_box, Finset.card_univ, Fintype.card_fin]
  rw [← hs]
  refine Finset.card_le_card_of_injOn _ ?_ (g.labelled_injective hL ht c).injOn
  intro x hx
  have hx' : ρ c x ≤ r := Set.Finite.mem_toFinset _ |>.mp hx
  have hu := g.upper c c x
  rw [g.origin,mem_box] at hu
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
  exact mem_box.mpr fun i => (hu i).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left B hx'))

end Geometry
end Rounding.Cover
