module
public import Hepta.PetalFan

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open scoped Classical

variable {L : Layout 7} {n : ℕ} {x : ℂ}

def present (w : Germ L x) (u : Iso) := decide (w.piece u)
def inside (w : Germ L x) (u : Iso) := decide (w.mother u)

theorem total (w : Germ L x) (u : Iso) :
    ∑ i, (present w (u.trans (L.f i).symm)).toNat = (inside w u).toNat := by
  by_cases h : w.mother u
  · obtain ⟨i,hi⟩ := (w.coverage u).mp h
    rw [Finset.sum_eq_single i]
    · simp [present,inside,h,hi]
    · intro j _ hji
      have hh : ¬w.piece (u.trans (L.f j).symm) := fun e => hji (w.unique u e hi)
      simp [present,hh]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [inside,h]
    · intro i _
      have hh : ¬w.piece (u.trans (L.f i).symm) := fun e => h ((w.coverage u).mpr ⟨i,e⟩)
      simp [present,hh]

namespace Fan
variable (F : Fan L n) (w : Germ L x)

def snapshot (u : Iso) : State where
  q i := present w ((F.site u (i%n) (decide (n ≤ i))).trans F.g.symm)
  a k := present w (F.site u k false)
  b k := present w (F.site u k true)
  p k := inside w (F.site u k false)

theorem q_term (u : Iso) (b : Bool) (k : ℕ) (hk : k<n) :
    (F.snapshot w u).q (idx n b k) = present w ((F.site u k b).trans F.g.symm) := by
  cases b
  · simp [snapshot,idx,Nat.mod_eq_of_lt hk,Nat.not_le_of_lt hk]
  · simp [snapshot,idx,Nat.add_mod_left,Nat.mod_eq_of_lt hk]

theorem first_eq (u : Iso) (k : ℕ) (b : Bool) :
    (F.site u k b).trans (L.f (F.perm 0)).symm = F.site u k b := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,F.single]

theorem second_eq (u : Iso) (k : ℕ) (b : Bool) :
    (F.site u k b).trans (L.f (F.perm 1)).symm = F.site u k (!b) := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,F.paired,site_apply,site_apply]
  cases b <;> simp

theorem third_eq (u : Iso) (k : ℕ) (b : Bool) :
    (F.site u k b).trans (L.f (F.perm 4)).symm =
      (F.site u k (b ^^ F.rev)).trans F.g.symm := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,
      F.middle,IsometryEquiv.apply_symm_apply,site_apply,site_apply]
  cases b <;> cases F.rev <;> simp

theorem local_law (u : Iso) : Law n (F.snapshot w u) := by
  refine ⟨F.rev,fun k hk b => ?_⟩
  have hp : inside w (F.site u k b) = inside w (F.site u k false) := by
    simp only [inside,site,w.symm _ _ (mirror_map _)]
  have eq := total w (F.site u k b)
  rw [← Equiv.sum_comp F.perm,hp] at eq
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at eq
  change (present w ((F.site u k b).trans (L.f (F.perm 0)).symm)).toNat +
    ((present w ((F.site u k b).trans (L.f (F.perm 1)).symm)).toNat +
    ((present w ((F.site u k b).trans (L.f (F.perm 2)).symm)).toNat +
    ((present w ((F.site u k b).trans (L.f (F.perm 3)).symm)).toNat +
     (present w ((F.site u k b).trans (L.f (F.perm 4)).symm)).toNat))) = _ at eq
  rw [F.first_eq,F.second_eq,F.before_eq,F.after_eq,F.third_eq] at eq
  rw [count,F.q_term _ _ _ _ (Nat.mod_lt _ F.pos),F.q_term _ _ _ _ (Nat.mod_lt _ F.pos),
      F.q_term _ _ _ _ hk]
  cases b <;> simp only [snapshot,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
    ite_true] at eq ⊢ <;> omega

end Fan
end Hepta.Petal
