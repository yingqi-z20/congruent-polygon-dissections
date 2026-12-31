module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Nat.Find

/-! A finite-order permutation sends the pieces of a hole into the
larger region. Follow the permutation only while inside the hole.
Each point outside its image has a unique first exit, and each point
outside the hole has exactly one originating point and exit time. -/

@[expose] public section
namespace Existence.Nine.Pair
open Function Set

variable {α : Type*} {L B : Set α} {f : α → α} {q : ℕ}

/-- The first time the path, including its starting point, is outside B. -/
def Exit (f : α → α) (B : Set α) (n : ℕ) (x : α) : Prop :=
  (∀ k, k < n → f^[k] x ∈ B) ∧ f^[n] x ∉ B

theorem Exit.unique {n m : ℕ} {x : α} (hn : Exit f B n x) (hm : Exit f B m x) : n = m :=
  le_antisymm (le_of_not_gt fun h => hm.2 (hn.1 _ h)) (le_of_not_gt fun h => hn.2 (hm.1 _ h))

theorem Exit.ends {n : ℕ} {x : α} (hn : Exit f B n x) (hx : x ∈ L) (hf : f '' B ⊆ L) :
    f^[n] x ∈ L := by
  cases n with
  | zero => exact hx
  | succ m => rw [iterate_succ_apply']; exact hf (mem_image_of_mem f (hn.1 m (Nat.lt_succ_self _)))

theorem exit_exists (hq : 0 < q) (hper : ∀ z, f^[q] z = z) {x : α} (hx : x ∉ f '' B) :
    ∃ n : Fin q, Exit f B n.val x := by
  classical
  have hi : ∃ k, k < q ∧ f^[k] x ∉ B := by
    refine ⟨q-1,by omega,fun h => hx ⟨_,h,?_⟩⟩
    rw [← iterate_succ_apply' f,show (q-1).succ = q by omega,hper]
  obtain ⟨hlt,hout⟩ := Nat.find_spec hi
  exact ⟨⟨Nat.find hi,hlt⟩,fun k hk => by
    by_contra hn
    exact Nat.find_min hi hk ⟨lt_trans hk hlt,hn⟩,hout⟩

theorem origin_exists (hq : 0 < q) (hper : ∀ z, f^[q] z = z) (hb : B ⊆ L)
    {y : α} (hy : y ∈ L) (ho : y ∉ B) :
    ∃ x ∈ L, x ∉ f '' B ∧ ∃ n : Fin q, Exit f B n.val x ∧ f^[n.val] x = y := by
  by_contra hn
  have extend (m : ℕ) (hm : m ≤ q) :
      ∃ x ∈ L, Exit f B m x ∧ f^[m] x = y := by
    induction m with
    | zero => exact ⟨y,hy,⟨fun _ h => False.elim (Nat.not_lt_zero _ h),ho⟩,rfl⟩
    | succ n ih =>
      obtain ⟨x,hx,hxt,he⟩ := ih (by omega)
      have hmem : x ∈ f '' B := by
        by_contra hnot
        exact hn ⟨x,hx,hnot,⟨n,hm⟩,hxt,he⟩
      obtain ⟨z,hz,rfl⟩ := hmem
      refine ⟨z,hb hz,⟨?_,hxt.2⟩,he⟩
      rintro (_|k) hk
      · exact hz
      · exact hxt.1 _ (Nat.lt_of_succ_lt_succ hk)
  obtain ⟨x,_,he,hy'⟩ := extend q le_rfl
  rw [hper] at hy'
  exact ho (hy' ▸ he.1 0 hq : y ∈ B)

private theorem origin_le (hinj : Injective f) {x z : α} {n m : ℕ}
    (hz : z ∉ f '' B) (hn : Exit f B n x) (he : f^[n] x = f^[m] z) : n ≤ m := by
  by_contra! h
  have hh : f^[n-m] x = z := by
    apply hinj.iterate m
    rw [← iterate_add_apply,Nat.add_sub_of_le h.le,he]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n-m ≠ 0 by omega)
  rw [hk,iterate_succ_apply'] at hh
  exact hz ⟨_,hn.1 k (by omega),hh⟩

theorem origin_unique (hinj : Injective f) {x z : α} {n m : ℕ}
    (hx : x ∉ f '' B) (hz : z ∉ f '' B) (hn : Exit f B n x) (hm : Exit f B m z)
    (he : f^[n] x = f^[m] z) : x = z ∧ n = m := by
  have e := le_antisymm (origin_le hinj hz hn he) (origin_le hinj hx hm he.symm)
  subst m
  exact ⟨hinj.iterate n he,rfl⟩

end Existence.Nine.Pair
