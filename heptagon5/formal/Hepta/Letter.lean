module
public import Hepta.Core42
public import Hepta.ResValue
public import Hepta.Exclude28

@[expose] public section
noncomputable section
namespace Hepta
open Gr Num Finset Function

/-- Slots 0,1,2 have the majority orientation. Slot 3 has the other.
The last slot has the majority orientation precisely when 'four' holds. -/
structure Names (g : Fin 5 → Placement) (b four : Bool) where
  e : Equiv.Perm (Fin 5)
  first : (g (e 0)).rev = b
  second : (g (e 1)).rev = b
  third : (g (e 2)).rev = b
  fourth : (g (e 3)).rev = !b
  fifth : (g (e 4)).rev = if four then b else !b

namespace Names
variable {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7} {m : ℕ}
variable (n : Names g b f)

theorem obtain_names (hg : L.realizes g) : ∃ b f, Nonempty (Names g b f) := by
  obtain ⟨b,h|h⟩ := larger hg
  · have ht : (part g (!b)).card = 2 := by have := part_card g b; omega
    obtain ⟨i,j,k,_,_,_,h⟩ := card_eq_three.mp h
    obtain ⟨u,v,_,ht⟩ := card_eq_two.mp ht
    obtain ⟨e,a₀,a₁,a₂,a₃,a₄⟩ := label_equiv h ht
    exact ⟨b,false,⟨⟨e,mem_part.mp (by simp [h,a₀]),mem_part.mp (by simp [h,a₁]),
      mem_part.mp (by simp [h,a₂]),mem_part.mp (by simp [ht,a₃]),
      mem_part.mp (show e 4 ∈ part g (!b) by simp [ht,a₄])⟩⟩⟩
  · have ht : (part g (!b)).card = 1 := by have := part_card g b; omega
    obtain ⟨i,j,k,v,_,_,_,_,_,_,h⟩ := card_eq_four.mp h
    obtain ⟨u,ht⟩ := card_eq_one.mp ht
    let e : Fin 5 → Fin 5 := ![i,j,k,u,v]
    have hs : Surjective e := by
      intro x
      have hh : x ∈ part g b ∨ x ∈ part g (!b) := by
        cases b <;> cases ht : (g x).rev <;> simp [ht]
      rw [h,ht] at hh
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with (rfl|rfl|rfl|rfl)|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨3,rfl⟩
    refine ⟨b,true,⟨⟨Equiv.ofBijective e ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,
      ?_,?_,?_,?_,?_⟩⟩⟩
    · exact mem_part.mp (show i ∈ part g b by simp [h])
    · exact mem_part.mp (show j ∈ part g b by simp [h])
    · exact mem_part.mp (show k ∈ part g b by simp [h])
    · exact mem_part.mp (show u ∈ part g (!b) by simp [ht])
    · exact mem_part.mp (show v ∈ part g b by simp [h])

theorem anchor (D : Diagram g m) :
    ∃ D' : Diagram g m, D'.values (n.e 0) = 1 ∧ D'.values (n.e 3) = 1 := by
  obtain ⟨D',h₀,h₁⟩ := D.reanchor n.first n.fourth
  exact ⟨D',(h₀ _ n.first).trans (div_self (Circle.coe_ne_zero _)),
    (h₁ _ n.fourth).trans (div_self (Circle.coe_ne_zero _))⟩

theorem side_sum {R : Type*} [AddCommMonoid R] (a : Fin 5 → R) :
    (∑ i ∈ part g b, a i) =
    a (n.e 0) + a (n.e 1) + a (n.e 2) + (if f then a (n.e 4) else 0) := by
  rw [part,sum_filter,← Equiv.sum_comp n.e,Fin.sum_univ_five]
  simp only [n.first,n.second,n.third,n.fourth,n.fifth]
  cases b <;> cases f <;> simp [add_assoc]

theorem back_sum {R : Type*} [AddCommMonoid R] (a : Fin 5 → R) :
    (∑ i ∈ part g (!b), a i) =
    a (n.e 3) + (if f then 0 else a (n.e 4)) := by
  rw [part,sum_filter,← Equiv.sum_comp n.e,Fin.sum_univ_five]
  simp only [n.first,n.second,n.third,n.fourth,n.fifth]
  cases b <;> cases f <;> simp

end Names

namespace Q42

structure Word where
  a : ℕ
  b : ℕ
  c : ℕ

def Word.atSlot (w : Word) (i : Fin 5) : ℕ := ![0,w.a,w.b,0,w.c] i

def Word.Small (w : Word) := w.a < 42 ∧ w.b < 42 ∧ w.c < 42

def Word.Full (w : Word) := (¬ (3 ∣ w.a ∧ 3 ∣ w.b ∧ 3 ∣ w.c)) ∧
    (¬ (7 ∣ w.a ∧ 7 ∣ w.b ∧ 7 ∣ w.c))

structure Spelling {g : Fin 5 → Placement} {b f : Bool}
    (n : Names g b f) (D : Diagram g 42) (z : ℂ) (w : Word) : Prop where
  prim : IsPrimitiveRoot z 42
  small : w.Small
  val : ∀ i, D.values (n.e i) = z ^ (w.atSlot i)

variable {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}
    {n : Names g b f} {D : Diagram g 42} {z : ℂ} {w : Word}

theorem spell (n : Names g b f) (D₀ : Diagram g 42) :
    ∃ D w, Spelling n D (root 42) w := by
  obtain ⟨D,h₀,h₃⟩ := n.anchor D₀
  have hr := root_primitive (by decide : 0 < 42)
  obtain ⟨a,ha,ea⟩ := hr.eq_pow_of_pow_eq_one (D.val_pow (n.e 1))
  obtain ⟨c,hc,ec⟩ := hr.eq_pow_of_pow_eq_one (D.val_pow (n.e 4))
  obtain ⟨b,hb,eb⟩ := hr.eq_pow_of_pow_eq_one (D.val_pow (n.e 2))
  refine ⟨D,⟨a,b,c⟩,hr,⟨ha,hb,hc⟩,fun i => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact h₀.trans (pow_zero _).symm
  · exact ea.symm
  · exact eb.symm
  · exact h₃.trans (pow_zero _).symm
  · exact ec.symm

theorem Spelling.full (s : Spelling n D z w) (he : ∀ i z, (g i).atPt z = L.f i z) :
    w.Full := by
  have h (m d : ℕ) (hm : d*m = 42) (h₁ : d ∣ w.a ∧ d ∣ w.b ∧ d ∣ w.c) : 21 ∣ m := by
    apply Layout.Period.twenty_one (L := L)
    apply (Layout.period_iff he).mpr
    apply D.has_period
    have ha (i) : D.values i ^ m = 1 := by
      obtain ⟨i,rfl⟩ := n.e.surjective i
      rw [s.val,← pow_mul,s.prim.pow_eq_one_iff_dvd,← hm]
      refine Nat.mul_dvd_mul ?_ (dvd_refl m)
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
      · exact dvd_zero _
      · exact h₁.1
      · exact h₁.2.1
      · exact dvd_zero _
      · exact h₁.2.2
    exact fun _ i _ j _ => (ha i).trans (ha j).symm
  exact ⟨fun ht => (by decide : ¬21 ∣ 14) (h 14 3 rfl ht),
    fun ht => (by decide : ¬21 ∣ 6) (h 6 7 rfl ht)⟩

end Q42
end Hepta
