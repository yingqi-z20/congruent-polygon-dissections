module

public import Poly.DirectSixUnivariate

@[expose] public section

/-!
# Rank at order thirty

There are twenty-two nonvanishing phases. Every nonzero obstruction along
one of the other eight intervals contributes another independent column.
-/

noncomputable section
namespace Poly.DirectSix.Series
open Matrix

theorem add_modes {F : Type} [Field F] [DecidableEq F] {m l : ℕ}
    {A : Matrix (Fin m) (Fin m) (PowerSeries F)} {r : F} (hr : IsPrimitiveRoot r m)
    (u : Fin m → F) (hu : ∀ s, Reaches A r s (u s))
    (e : Fin l → Fin m) (hi : Function.Injective e) (hz : ∀ j, u (e j) = 0)
    (b : Fin l → F) (hb : ∀ j, Reaches A r (e j) (b j)) :
    (Finset.univ.filter fun s => u s ≠ 0).card + (Finset.univ.filter fun j => b j ≠ 0).card ≤
      (A.map (embed F)).rank := by
  classical
  let v := Function.extend e b u
  have hv : ∀ s, Reaches A r s (v s) := by
    intro s
    by_cases hs : ∃ j, e j = s
    · obtain ⟨j,rfl⟩ := hs
      simpa only [v,hi.extend_apply] using hb j
    · simpa only [v,Function.extend_apply' _ _ _ hs] using hu s
  have h := leading_rank hr v hv
  rw [Fintype.card_subtype] at h
  apply le_trans _ h
  let X := Finset.univ.filter fun s => u s ≠ 0
  let Y := Finset.univ.filter fun j => b j ≠ 0
  have hd : Disjoint X (Y.image e) := by
    refine Finset.disjoint_left.mpr fun s hs ht => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hs).2 (hz j)
  rw [← Finset.card_image_of_injective Y hi,← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases Finset.mem_union.mp hs with hx|hy
  · have hs' := (Finset.mem_filter.mp hx).2
    have hn : ¬ ∃ j, e j = s := by
      rintro ⟨j,rfl⟩
      exact hs' (hz j)
    simpa only [v,Function.extend_apply' _ _ _ hn] using hs'
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    simpa only [v,hi.extend_apply] using (Finset.mem_filter.mp hj).2

instance prime61 : Fact (Nat.Prime 61) := ⟨by decide⟩
local notation "K" => ZMod 61

namespace Gaps

def start : Fin 8 → ℕ := ![11,17,29,7,13,19,1,23]
def len : Fin 8 → ℕ := ![2,2,2,4,4,4,6,6]
def target : Fin 8 → Fin 30 := ![13,19,1,11,17,23,7,29]

def gain (w : Fin 6 → K) (i : Fin 8) :=
  remainder (band 4 exponents w (start i)) (len i)

theorem intervals (j : Fin 8) :
    len j ≤ 6 ∧ (start j + len j)%30 = (target j).val ∧
    phase (4:K) exponents (start j) = 0 ∧ phase (4:K) exponents (target j) = 0 ∧
    ∀ i : Fin 6, 0 < i.val → i.val < len j → phase (4:K) exponents (start j+i.val) ≠ 0 := by
  revert j
  decide +kernel

theorem bound {w : Fin 6 → K} {v : Fin 30 → Fin 6 → PowerSeries K}
    (hv : ∀ j i, ExpTo (linear 4 w j i) (v j i)) :
    22 + (Finset.univ.filter fun j => gain w j ≠ 0).card ≤
      ((indexed 30 exponents v).map (embed K)).rank := by
  have he : (Finset.univ.filter fun s : Fin 30 => phase (4:K) exponents s ≠ 0).card = 22 :=
    by decide +kernel
  rw [← he]
  refine add_modes rho30 _ (phase_reaches rho30.pow_eq_one hv exponents) target
    (by unfold Function.Injective; decide +kernel)
    (fun i => (intervals i).2.2.2.1) _ ?_
  intro j
  obtain ⟨hl,ht,hs,ht',hi⟩ := intervals j
  exact gap_reaches rho30.pow_eq_one exponents hv _ _ (by omega) _ ht hs ht'
    fun l hp hu => hi ⟨l,by omega⟩ hp hu

end Gaps
end Poly.DirectSix.Series
