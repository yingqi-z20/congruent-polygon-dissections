module

public import Rounding.CoverCount

@[expose] public section

/-! One pass through the temporary labels constructs a maximal net and colours it. -/

noncomputable section
namespace Rounding.Cover
open scoped Classical

variable {V : Type} {A B d L : ℕ}
  {ρ : V → V → ℕ} {π : V → V → Grid d} {t : V → Fin A}

/-- The invariant after processing temporary labels below k. -/
structure Ready (ρ : V → V → ℕ) (t : V → Fin A) (B L k : ℕ)
    (f : V → Option (Fin (J B d))) : Prop where
  past : ∀ x j, f x = some j → (t x).val < k
  covered : ∀ x, (t x).val < k → Blocked ρ L f x
  spaced : ∀ x y j j', f x = some j → f y = some j' → x ≠ y →
    L < ρ x y ∧ (j = j' → conflict B L < ρ x y)

/-- Newly admitted centres are separated from the old net. -/
theorem offer_spaced {f : V → Option (Fin (J B d))} {x y : V} {j j' : Fin (J B d)}
    (hn : offer ρ L f x = some j) (ho : f y = some j') :
    L < ρ x y ∧ (j = j' → conflict B L < ρ x y) := by
  unfold offer at hn
  split_ifs at hn with hb hf
  have he := Option.some.inj hn
  have hm : j ∈ free ρ L f x := he ▸ (free ρ L f x).min'_mem hf
  refine ⟨lt_of_not_ge fun h => hb ⟨y,j',ho,h⟩,?_⟩
  intro hj
  exact lt_of_not_ge fun h => (Finset.mem_filter.mp hm).2 ⟨y,hj.symm ▸ ho,h⟩

theorem Ready.advance (g : Geometry ρ π B) (hL : B ≤ L) (ht : Initial ρ t B L)
    {f : V → Option (Fin (J B d))} {k : ℕ} (r : Ready ρ t B L k f) :
    Ready ρ t B L (k+1) (fun x => if (t x).val = k then offer ρ L f x else f x) := by
  let f' := fun x => if (t x).val = k then offer ρ L f x else f x
  have hold (x j) (hx : f x = some j) : f' x = some j := by
    exact (ite_eq_right (r.past x j hx).ne).trans hx
  have hcase (x j) (hx : f' x = some j) :
      f x = some j ∨ (t x).val = k ∧ offer ρ L f x = some j := by
    unfold f' at hx
    split at hx
    · exact .inr ⟨by assumption,hx⟩
    · exact .inl hx
  change Ready ρ t B L (k+1) f'
  constructor
  · intro x j hx
    rcases hcase x j hx with h|⟨h,_⟩
    · exact (r.past x j h).trans (Nat.lt_succ_self _)
    · omega
  · intro x hx
    by_cases hb : Blocked ρ L f x
    · obtain ⟨y,j,hy,hd⟩ := hb
      exact ⟨y,j,hold y j hy,hd⟩
    have hk : (t x).val = k := by
      have := mt (r.covered x) hb
      omega
    have hf : (free ρ L f x).Nonempty :=
      g.free_nonempty hL x fun u v i j hu hv hne => (r.spaced u v i j hu hv hne).1
    refine ⟨x,(free ρ L f x).min' hf,?_,by rw [g.refl]; exact Nat.zero_le _⟩
    simp only [f',hk,ite_true,offer,ite_eq_right hb,dite_eq_left hf]
  · intro x y j j' hx hy hne
    rcases hcase x j hx with hxo|⟨hkx,hxn⟩ <;> rcases hcase y j' hy with hyo|⟨hky,hyn⟩
    · exact r.spaced _ _ _ _ hxo hyo hne
    · have h := offer_spaced hyn hxo
      rw [g.symm]
      exact ⟨h.1,fun he => h.2 he.symm⟩
    · exact offer_spaced hxn hyo
    · have hd : conflict B L < ρ x y :=
        lt_of_not_ge fun he => hne (ht x y he (Fin.ext (hkx.trans hky.symm)))
      exact ⟨(g.le_conflict hL).trans_lt hd, fun _ => hd⟩

theorem ready (g : Geometry ρ π B) (hL : B ≤ L) (ht : Initial ρ t B L) (k : ℕ) :
    Ready ρ t B L k (state B d L ρ t k) := by
  induction k with
  | zero =>
    constructor
    · simp [state]
    · simp
    · simp [state]
  | succ k ih =>
    exact ih.advance g hL ht

theorem valid (g : Geometry ρ π B) (hL : B ≤ L) (ht : Initial ρ t B L) :
    Valid ρ π B L (colour B d L ρ t) := by
  have r := ready g hL ht A
  have hc (x) := r.covered x (t x).isLt
  constructor
  · exact hc
  · exact fun x y j k hx hy hne => (r.spaced x y j k hx hy hne).1
  · exact fun x y j hx hy hne => (r.spaced x y j j hx hy hne).2 rfl
  · intro x y he
    obtain ⟨c,j,hj,hd⟩ := hc x
    exact ⟨c,j,hj,g.core hL hd he⟩
  · intro c c' j hc hc' hne x y hx hy
    exact g.apart hL ((r.spaced _ _ _ _ hc hc' hne).2 rfl) hx hy
  · exact g.finite hL ht

end Rounding.Cover
