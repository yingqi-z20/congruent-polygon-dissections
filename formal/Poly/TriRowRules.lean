module

public import Poly.TriRowPieces

@[expose] public section

/-! Soundness of the primitive word rules for the integer row profiles. -/

namespace Poly.TriWords.Row

private theorem of_patch {m n : ℕ} {u v : Word} {a b : Profile} (h : Patch m n a b)
    (hu : u.length = n) (hv : v.length = n)
    (hl : ∀ i < n, a i = entry u i) (hr : ∀ i < n, b i = entry v i) :
    Realizes m u v := by
  refine ⟨hu.trans hv.symm,?_⟩
  rw [hu]
  exact (h.congr hl hr).move

private theorem lenRun (j : ℤ) (m : ℕ) : (run j m).length = m := List.length_replicate
private theorem lenDesc (j : ℤ) (m : ℕ) : (desc j m).length = m := by
  simp only [desc,List.length_map,List.length_range]

private theorem entry_last {u : Word} {m : ℕ} (j : ℤ) (h : u.length = m) :
    entry (u ++ [j]) m = j := by
  rw [entry_right h.le,h,Nat.sub_self,entry_zero]

theorem Realizes.vert (m : ℕ) (j : ℤ) : Realizes m (run j (2*m+1)) (run (j+1) (2*m+1)) :=
  of_patch (post_patch m j) (lenRun ..) (lenRun ..)
    (fun _ hi => (entry_run _ hi).symm) (fun _ hi => (entry_run _ hi).symm)

theorem Realizes.slant (m : ℕ) (j : ℤ) :
    Realizes m (desc j (2*m+1)) (desc (j+1) (2*m+1)) := by
  apply of_patch ((post_patch m (-j-1)).reflect 0) (lenDesc ..) (lenDesc ..)
  all_goals intro i hi; rw [rev,entry_desc _ hi]; omega

theorem Realizes.flat (m : ℕ) (j : ℤ) :
    Realizes m (run j (m+1)) ((j+↑m+1) :: run (j+1) m) := by
  refine of_patch (flat_patch m j) (lenRun ..) (by rw [List.length_cons,lenRun])
    (fun _ hi => (entry_run _ hi).symm) ?_
  rintro (_|i) hi
  · rfl
  · rw [entry_succ,entry_run _ (Nat.lt_of_succ_lt_succ hi)]
    rfl

theorem Realizes.back (m : ℕ) (j : ℤ) :
    Realizes m (run j m ++ [j+↑m+1]) (run (j+1) (m+1)) := by
  have hl : (run j m ++ [j+↑m+1]).length = m+1 := by rw [List.length_append,lenRun]; rfl
  refine ⟨hl.trans (lenRun ..).symm,?_⟩
  rw [hl]
  refine Move.trans (b := backLeft m j) (Move.of_dvd ?_)
    ((back_patch m j).move.congr (fun _ _ => rfl) (fun _ hi => (entry_run _ hi).symm))
  intro i hi
  by_cases h : i = m
  · subst i
    rw [entry_last _ (lenRun ..)]
    refine ⟨-1,?_⟩
    unfold backLeft
    omega
  · have lt : i < m := by omega
    rw [entry_left (by rw [lenRun]; exact lt),entry_run _ lt,backLeft,ite_eq_right h,sub_self]
    exact dvd_zero _

theorem Realizes.diag (m : ℕ) (j : ℤ) :
    Realizes m (desc j (m+1)) (desc (j+1) m ++ [j+1]) := by
  apply of_patch ((back_patch m (-j-1)).reflect 0) (lenDesc ..)
    (by rw [List.length_append,lenDesc]; rfl)
  · intro i hi
    rw [rev,entry_desc _ hi]
    omega
  · intro i hi
    by_cases h : i = m
    · subst i
      rw [entry_last _ (lenDesc ..),rev,backLeft,ite_eq_left rfl]
      omega
    · have lt : i < m := by omega
      rw [entry_left (by rw [lenDesc]; exact lt),entry_desc _ lt,rev,backLeft,ite_eq_right h]
      omega

theorem Realizes.other (m : ℕ) (j : ℤ) :
    Realizes m (j :: desc (j+↑m-1) m) (desc (j+↑m+1) m ++ [j+1]) := by
  apply of_patch ((flat_patch m (-j-m-1)).reflect 0) (by rw [List.length_cons,lenDesc])
    (by rw [List.length_append,lenDesc]; rfl)
  · rintro (_|i) hi
    · rw [entry_zero,rev,flatRight,ite_eq_left rfl]
      omega
    · rw [entry_succ,entry_desc _ (Nat.lt_of_succ_lt_succ hi),rev,flatRight,
        ite_eq_right (Nat.succ_ne_zero i)]
      omega
  · intro i hi
    by_cases h : i = m
    · subst i
      rw [entry_last _ (lenDesc ..),rev]
      omega
    · have lt : i < m := by omega
      rw [entry_left (by rw [lenDesc]; exact lt),entry_desc _ lt,rev]
      omega

end Poly.TriWords.Row
