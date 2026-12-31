module

public import Existence.Nine.PathGroup

/-! Network-independent folding. A point of the central disk has a vertex,
and a uniformly short path implements each allowed small shift there.
These paths suffice to realize the entire step group on representatives,
with no continuity or measurability of the chosen reductions required. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Paths
open Rounding

variable {V E : Type} {G : Graph V E} {a p q : Γ} {z : ℂ} {k : ℕ}

def Center (z : ℂ) := {x : Γ // ‖z + (x:ℂ)‖ ≤ 3/20}

def Period (a x : Γ) := ∃ m n : ℤ, x = m • a + n • turn a 3

def Jumps (G : Graph V E) (a : Γ) (z : ℂ) (node : Center z → V) (k : ℕ) :=
  ∀ (x y : Center z) (j : ℕ), Axis a (y.val - x.val) j → G.Link (node x) (node y) k

variable {node : Center z → V}

private theorem advance (hs : Jumps G a z node k) (hp : Axis a p 0) (hq : Axis a q 3)
    (ha : ‖(a:ℂ)‖ ≤ 1 / 20) (x y : Center z)
    (hy : ‖z + (y.val:ℂ)‖ ≤ 2*‖(a:ℂ)‖) {m n : ℕ}
    (he : y.val - x.val = m • p + n • q) (N : ℕ) (hN : m + n ≤ N) :
    G.Link (node x) (node y) (N*k) := by
  induction N generalizing x m n with
  | zero =>
    rw [show m = 0 by omega, show n = 0 by omega, zero_smul, zero_smul, zero_add] at he
    have hh : y = x := Subtype.ext (sub_eq_zero.mp he)
    rw [hh]
    exact .refl G _ _
  | succ N ih =>
    by_cases h0 : 0 < m+n
    · have he' : z + (x.val:ℂ) + (m • (p:ℂ) + n • (q:ℂ)) = z + (y.val:ℂ) := by
        rw [← AddSubgroup.coe_nsmul, ← AddSubgroup.coe_nsmul, ← AddSubgroup.coe_add,
          ← he, AddSubgroup.coe_sub, add_assoc, add_sub_cancel]
      have ht := next_step hp hq ha x.property h0 (he' ▸ hy)
      rw [Nat.succ_mul, add_comm]
      rcases ht with ⟨hm,hh⟩|⟨hn,hh⟩
      · let u : Center z := ⟨x.val+p,by rwa [AddSubgroup.coe_add, ← add_assoc]⟩
        have h₁ := hs x u 0 (by change Axis a (x.val+p-x.val) 0; rwa [add_sub_cancel_left])
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        refine h₁.trans (ih u (m := m) (n := n) ?_ (by omega))
        change y.val - (x.val + p) = _
        rw [← sub_sub, he, add_sub_right_comm, succ_nsmul,add_sub_cancel_right]
      · let u : Center z := ⟨x.val+q,by rwa [AddSubgroup.coe_add, ← add_assoc]⟩
        have h₁ := hs x u 3 (by change Axis a (x.val+q-x.val) 3; rwa [add_sub_cancel_left])
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        refine h₁.trans (ih u (m := m) (n := n) ?_ (by omega))
        change y.val - (x.val + q) = _
        rw [← sub_sub, he, add_sub_assoc, succ_nsmul,add_sub_cancel_right]
    · rw [show m = 0 by omega, show n = 0 by omega, zero_smul, zero_smul, zero_add] at he
      have hh : y = x := Subtype.ext (sub_eq_zero.mp he)
      rw [hh]
      exact .refl G _ _

private theorem signed (a : Γ) (j : ℕ) (m : ℤ) :
    ∃ (p : Γ) (n : ℕ), Axis a p j ∧ m • turn a j = n • p := by
  rcases Int.eq_nat_or_neg m with ⟨n,rfl|rfl⟩
  · exact ⟨_,n,Or.inl rfl,by simp⟩
  · exact ⟨_,n,Or.inr rfl,by simp⟩

private theorem walk_bound (ha : 0 < ‖(a:ℂ)‖) (ha' : ‖(a:ℂ)‖ ≤ 1/20) (k : ℕ) :
    ∃ K, ∀ {V E : Type} (G : Graph V E) {z : ℂ} (node : Center z → V),
      Jumps G a z node k → ∀ x y : Center z,
      ‖z + (y.val:ℂ)‖ ≤ 2*‖(a:ℂ)‖ → Period a (y.val - x.val) → G.Link (node x) (node y) K := by
  obtain ⟨N,hN⟩ := bound_steps ha
  refine ⟨N*k,?_⟩
  rintro V E G z node hs x y hy ⟨b,c,hbc⟩
  obtain ⟨p,m,hp,hm⟩ := signed a 0 b
  obtain ⟨q,n,hq,hn⟩ := signed a 3 c
  rw [turn_zero] at hm
  rw [hm,hn] at hbc
  refine advance hs hp hq ha' x y hy hbc N (hN hp hq _ _ ?_)
  rw [← AddSubgroup.coe_nsmul, ← AddSubgroup.coe_nsmul, ← AddSubgroup.coe_add,
      ← hbc, AddSubgroup.coe_sub, ← add_sub_add_left_eq_sub (y.val:ℂ) (x.val:ℂ) z]
  exact (norm_sub_le _ _).trans ((add_le_add y.property x.property).trans (by norm_num))

theorem fold (ha : 0 < ‖(a:ℂ)‖) (ha' : ‖(a:ℂ)‖ ≤ 1/20) (k : ℕ) :
    ∃ K, ∀ {V E : Type} (G : Graph V E) (z : ℂ) (node : Center z → V),
      Jumps G a z node k → ∃ f : Γ → V, (∀ x : Center z, G.Link (node x) (f x.val) K) ∧
      Generate.Steps G f (Set.range (turn a)) (k+K) := by
  obtain ⟨K,hK⟩ := walk_bound ha ha' k
  refine ⟨K,?_⟩
  intro V E G z node hs
  have ex (x : Γ) : ∃ u : Center z, ‖z + (u.val:ℂ)‖ ≤ 2*‖(a:ℂ)‖ ∧ Period a (u.val - x) := by
    obtain ⟨m,n,h⟩ := reduce ha (z + (x:ℂ))
    rw [add_assoc, ← AddSubgroup.coe_add] at h
    refine ⟨⟨_,h.trans (by linarith)⟩,h,m,n,?_⟩
    exact add_sub_cancel_left _ _
  choose g hg using ex
  refine ⟨fun x => node (g x), fun x => hK G node hs x (g x.val) (hg _).1 (hg _).2,?_⟩
  rintro x _ ⟨j,rfl⟩
  let b := turn a j
  have hb : ‖z + (((g x).val + b : Γ):ℂ)‖ ≤ 3/20 := by
    rw [AddSubgroup.coe_add, ← add_assoc]
    refine (norm_add_le _ _).trans ?_
    have h := (hg x).1
    rw [show ‖(b:ℂ)‖ = ‖(a:ℂ)‖ from turn_norm _ _]
    linarith
  let v : Center z := ⟨_,hb⟩
  refine (hs (g x) v j ?_).trans (hK G node hs v (g (x+b)) (hg _).1 ?_)
  · exact Or.inl (add_sub_cancel_left _ _)
  obtain ⟨m,n,h₁⟩ := (hg x).2
  obtain ⟨r,s,h₂⟩ := (hg (x+b)).2
  refine ⟨r-m,s-n,?_⟩
  change (g (x+b)).val - ((g x).val + b) = _
  rw [sub_smul,sub_smul,sub_add_sub_comm, ← h₂, ← h₁]
  abel

end Existence.Nine.Paths
