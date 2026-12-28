module
public import Hepta.OffCenter
public import Hepta.OffAlphabet

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal

namespace Model
variable {L : Layout 7} (F : Model L) {x : ℂ}

open scoped Classical
variable (w : Germ L x)


def digit (u : Iso) (k : ℕ) : Digit :=
  let v := F.site u k false
  ⟨F.q w u k false,F.q w u k true,
   F.q w (v.trans F.back) 0 (false ^^ F.rev),
   F.q w (v.trans F.back) 0 (true ^^ F.rev),
   F.singleAt w v false,F.singleAt w v true,inside w v⟩

def row (u : Iso) : Row := ⟨F.digit w u 0,F.digit w u 1,F.digit w u 2⟩

theorem row_at (u : Iso) {k : ℕ} (hk : k<3) :
    (F.row w u).atK k=F.digit w u k := by interval_cases k <;> rfl

theorem rotate_sum (u : Iso) {k : ℕ} (hk : k<3) (b : Bool) :
    (F.q w u k b).toNat + ((F.q w (F.site u k false) 1 b).toNat +
      (F.q w (F.site u k false) 2 b).toNat) = F.number w u b := by
  rw [q_shift,q_shift,number]
  interval_cases k <;> norm_num <;> omega

theorem row_entry (u : Iso) : F.row w u ∈ Row.table := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, F.number w u false=b.toNat := by
    have := F.at_most w u false
    by_cases h : F.number w u false=0
    · exact ⟨false,h⟩
    exact ⟨true,by simp only [Bool.toNat_true];omega⟩
  have hb' : F.number w u true=b.toNat := (F.balanced_all w u).symm.trans hb
  apply Row.entry (b:=b)
  refine ⟨⟨hb,hb'⟩,?_⟩
  intro k hk
  rw [F.row_at w u hk]
  have hm := F.rotate_sum w u hk false
  have hn := F.rotate_sum w u hk true
  have hh := F.law w (F.site u k false) false
  have hl := F.law w (F.site u k false) true
  simp only [Digit.valid,digit]
  omega

theorem row_same (u : Iso) {k : ℕ} (hk : k<3)
    (h : ((F.row w u).atK k).q ≠ ((F.row w u).atK k).r) : F.diff w u k≠0 := by
  rw [F.row_at w u hk] at h
  simp only [digit] at h
  rw [diff]
  cases he : F.q w u k false <;> cases hh : F.q w u k true <;> simp_all

end Model
end Hepta.Offset
