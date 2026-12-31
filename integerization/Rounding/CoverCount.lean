module

public import Rounding.CoverGeometry

@[expose] public section

/-! Bound the number of mutually separated centres near a point using one chart at that point. -/

noncomputable section
namespace Rounding.Cover
open scoped Classical

variable {V : Type} {A B d L : ℕ}
  {ρ : V → V → ℕ} {π : V → V → Grid d} {t : V → Fin A}

/-- Coarsen a chart by integer division, with half-open cells of side n. -/
def coarse (n : ℕ) (x : Grid d) : Grid d := fun i => x i / (n : ℤ)

theorem coarse_mem {n r : ℕ} (hn : 0 < n) {x : Grid d}
    (hx : x ∈ box 0 (r*n)) : coarse n x ∈ box 0 r := by
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  simp only [mem_box,Pi.zero_apply,sub_zero,Nat.cast_mul,coarse,abs_le] at hx ⊢
  intro i
  constructor
  · rw [Int.le_ediv_iff_mul_le hp, neg_mul]
    exact (hx i).1
  · rw [Int.ediv_le_iff_le_mul hp]
    exact (hx i).2.trans_lt (lt_add_of_pos_right _ hp)

theorem coarse_close {n : ℕ} (hn : 0 < n) {x y : Grid d}
    (he : coarse n x = coarse n y) : y ∈ box x (n-1) := by
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  apply mem_box.mpr
  intro i
  have hx := Int.ediv_mul_le (x i) hp.ne'
  have hy := Int.ediv_mul_le (y i) hp.ne'
  have hx' := Int.lt_ediv_add_one_mul_self (x i) hp
  have hy' := Int.lt_ediv_add_one_mul_self (y i) hp
  have hi : x i / (n:ℤ) = y i / (n:ℤ) := congrFun he i
  rw [hi] at hx hx'
  rw [add_mul,one_mul] at hx' hy'
  rw [abs_le]
  omega

namespace Geometry
variable (g : Geometry ρ π B)
include g

theorem coarse_near (hL : B ≤ L) {x y : V} (h : ρ x y ≤ conflict B L) :
    coarse (L/B) (π x y) ∈ box 0 (24*B^4) := by
  have hn := Nat.div_pos hL g.pos
  have hl : L ≤ 2*(B*(L/B)) := by
    have h₁ := Nat.mod_lt L g.pos
    have h₂ := Nat.le_mul_of_pos_right B hn
    have h₃ := Nat.div_add_mod L B
    omega
  have hu : B * ρ x y ≤ 24*B^4*(L/B) := calc
    _ ≤ B * conflict B L := Nat.mul_le_mul_left _ h
    _ = 12*B^3*L := by unfold conflict; ring
    _ ≤ 12*B^3*(2*(B*(L/B))) := Nat.mul_le_mul_left _ hl
    _ = _ := by ring
  have hc := g.upper x x y
  rw [g.origin,mem_box] at hc
  exact coarse_mem hn (mem_box.mpr fun i => (hc i).trans (Int.ofNat_le.mpr hu))

theorem coarse_dist (hL : B ≤ L) {c x y : V}
    (he : coarse (L/B) (π c x) = coarse (L/B) (π c y)) : ρ x y ≤ L := by
  have hn := Nat.div_pos hL g.pos
  have h := g.lower c x y _ (coarse_close hn he)
  rw [Nat.sub_add_cancel hn] at h
  exact h.trans (Nat.mul_div_le _ _)

/-- The packing bound does not involve the scale, the temporary palette
or the global size of the component. -/
theorem packing (hL : B ≤ L) (c : V) {s : Finset V}
    (hs : ∀ x ∈ s, ρ c x ≤ conflict B L)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → L < ρ x y) :
    s.card < J B d := by
  have hb : s.card ≤ (box (0 : Grid d) (24*B^4)).card := by
    refine Finset.card_le_card_of_injOn (fun x => coarse (L/B) (π c x))
      (fun x hx => g.coarse_near hL (hs x hx)) ?_
    intro x hx y hy he
    exact by_contra fun h => (hsep _ hx _ hy h).not_ge (g.coarse_dist hL he)
  rw [card_box] at hb
  exact Nat.lt_succ_of_le hb

/-- Use the bound only on a finite list of witnesses, even for an infinite component. -/
theorem free_nonempty (hL : B ≤ L) (c : V) {f : V → Option (Fin (J B d))}
    (hsep : ∀ x y j k, f x = some j → f y = some k → x ≠ y → L < ρ x y) :
    (free ρ L f c).Nonempty := by
  by_contra h
  have used (j : Fin (J B d)) : ∃ y, f y = some j ∧ ρ c y ≤ conflict B L := by
    by_contra ha
    exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,ha⟩⟩
  choose y hy hd using used
  have hi : Function.Injective y := by
    intro a b hab
    exact Option.some.inj ((hy a).symm.trans (by rw [hab,hy]))
  let s := Finset.univ.image y
  have hmem (x : V) (hx : x ∈ s) : ∃ j, y j = x :=
    let ⟨j,_,he⟩ := Finset.mem_image.mp hx
    ⟨j,he⟩
  have hc : s.card < J B d := by
    apply g.packing hL c
    · intro x hx
      obtain ⟨j,rfl⟩ := hmem _ hx
      exact hd j
    · intro x hx x' hx'
      obtain ⟨j,rfl⟩ := hmem _ hx
      obtain ⟨k,rfl⟩ := hmem _ hx'
      exact hsep _ _ _ _ (hy j) (hy k)
  unfold s at hc
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ,
    Fintype.card_fin] at hc
  exact (Nat.lt_irrefl _) hc

end Geometry
end Rounding.Cover
