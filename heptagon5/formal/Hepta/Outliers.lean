module
public import Hepta.GridCount

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Num
variable {F} {n : ℕ}

/-- A singular frequency outside the two triangle classes. -/
structure Out (F : Frame) (j n : ℕ) : Prop where
  singular : F.D.Sing j
  nonmatch : ¬ F.D.agrees j
  order : atOrder F.m j=n

def has (F : Frame) (n : ℕ) := ∃ j, F.Out j n

theorem has.dvd (h : F.has n) : n ∣ F.m := by
  obtain ⟨j,hj⟩ := h
  rw [← hj.order]
  exact at_period F.mpos _

theorem has.canon (h : F.has n) (e : F.m = k*n) : F.Out k n := by
  obtain ⟨j,hj⟩ := h
  have hn : 0 < n := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ e.symm) F.mpos
  have hk : 0 < k := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ e.symm) F.mpos
  have hl : F.m ∣ j*n := (at_dvd F.mpos).mp (dvd_of_eq hj.order)
  have hw : k ∣ j := (Nat.mul_dvd_mul_iff_right hn).mp (by rw [← e];exact hl)
  refine ⟨F.D.canon F.mpos hj.singular (by rw [hj.order,e]),?_,?_⟩
  · intro ha
    exact F.rare_ratio hj.singular hj.nonmatch ((F.six ha).trans (Nat.mul_dvd_mul hw (by decide)))
  apply Nat.dvd_antisymm ((at_dvd F.mpos).mpr (dvd_of_eq e))
  apply (Nat.mul_dvd_mul_iff_left hk).mp
  rw [← e]
  exact (at_dvd F.mpos).mp dvd_rfl

theorem Out.aligned (h : F.Out j n) (i : Fin 3) : (F.u i^j)^n=1 := by
  rw [← pow_mul]
  exact F.period_iff.mp ((at_dvd F.mpos).mp (dvd_of_eq h.order)) i

theorem Out.action (h : F.Out j n) (hk : k.Coprime n) : F.D.Sing (j*k) :=
  F.action h.singular (by rw [h.order];exact hk)

theorem Out.mul7 (_h : F.Out j n) (hk : F.D.Sing (7*j)) : F.D.agrees (7*j) :=
  F.agrees_seven hk (dvd_mul_right ..)

theorem Out.split21 {b : Bool} (h : F.Out j 21) : (part F.g b).card ≠ 3 := by
  intro hs
  have ht : (part F.g (!b)).card=2 := by have := part_card F.g b;omega
  have hp (i) : raise F.D.values j i ^ 21 = 1 := by
    rw [← h.order]
    exact F.D.at_pow F.mpos j i
  obtain ⟨x,y⟩ := odd_five hs ht (by decide : Odd 21) hp ((F.D.sing_at (b:=b)).mp h.singular)
  have hn := F.D.order_dvd F.mpos F.fit rfl (Diagram.same_both x y)
  rw [h.order] at hn
  exact (by decide : ¬ 21 ∣ 5) hn

variable (F)

theorem pop (b) : (part F.g b).card = 1+F.count b := by
  have e := pack_sum (fun a => if a.rev=b then (1:ℕ) else 0) F.P
  rw [part,count,card_eq_sum_ones,card_eq_sum_ones,sum_filter,sum_filter,g,e]
  cases b <;> simp [one,flip]

theorem common_iff : F.unified ↔ F.count false=0 ∨ F.count true=0 := by
  have e (b) : F.count b=0 ↔ ∀ i, (F.P i).rev≠b := by
    simp [count,card_eq_zero,filter_eq_empty_iff]
  rw [e,e]
  constructor
  · intro hu
    cases h : (F.P 0).rev
    · exact .inr fun i => by rw [hu i,h];decide
    exact .inl fun i => by rw [hu i,h];decide
  rintro (h|h) i <;> have hi := h i <;> have h₀ := h 0 <;> simp_all

theorem uniform21 (h : F.has 21) : F.unified := by
  obtain ⟨j,hj⟩ := h
  have h₀ := hj.split21 (b:=false)
  have h₁ := hj.split21 (b:=true)
  rw [F.pop] at h₀ h₁
  rw [F.common_iff]
  have := F.sizes
  omega

end Hepta.Mirror.Frame

