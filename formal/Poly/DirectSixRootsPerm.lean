module

public import Poly.DirectSixRootsSplit

@[expose] public section

/-! A surjection from six terms to five classes has one double class.
Cyclically start the class labels there and enumerate the other four
in their positive order. -/

noncomputable section
namespace Poly.DirectSix.Roots
open Hepta Finset

def tag : Fin 6 → Fin 5 := ![1,2,3,4,0,0]

private theorem arrange (a : Fin 6 → Fin 5) (ha : Function.Surjective a) :
    ∃ (e : Equiv.Perm (Fin 6)) (d : Fin 5), ∀ i, a (e i) = d + tag i := by
  obtain ⟨f,hf⟩ := ha.hasRightInverse
  have hn : ¬Function.Surjective f := by
    intro h
    have hc := Fintype.card_le_of_surjective _ h
    simp at hc
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  let d := a k
  let g (i : Fin 6) := if i = 5 then k else f (d + tag i)
  have hg (i) : a (g i) = d + tag i := by
    by_cases h : i = 5
    · rw [h,show g 5 = k by simp [g],show tag 5 = 0 by decide,add_zero]
    exact (congrArg a (ite_eq_right h)).trans (hf _)
  have hi : Function.Injective g := by
    intro i j he
    have ht := congrArg a he
    rw [hg,hg,add_right_inj] at ht
    by_cases hx : i = 5
    · by_cases hy : j = 5
      · exact hx.trans hy.symm
      · simp [g,hx,hy] at he
        exact (hk _ he.symm).elim
    by_cases hy : j = 5
    · simp [g,hx,hy] at he
      exact (hk _ he).elim
    exact (by decide : ∀ i j, i ≠ 5 → j ≠ 5 → tag i = tag j → i = j) i j hx hy ht
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),d,hg⟩

theorem pattern {u : Fin 6 → ℂ} {t : ℕ} (S : Split u 5 t (root 5))
    (ha : Function.Surjective S.a) (hc : ∀ a b, S.coeff a = S.coeff b) :
    ∃ e : Equiv.Perm (Fin 6), ∀ i : Fin 6, i.val < 4 →
      u (e i) = (u (e 4) + u (e 5)) * root 5 ^ (i.val+1) := by
  obtain ⟨e,d,he⟩ := arrange S.a ha
  have h (a : Fin 5) : ∑ i ∈ univ.filter (fun i => tag i = a), u (e i) =
      ((S.coeff d:ℂ) * root 5 ^ d.val) * root 5 ^ a.val := by
    have hg := S.grouped (d+a)
    rw [hc _ d,sum_filter,← Equiv.sum_comp e] at hg
    simp only [he,add_right_inj] at hg
    rw [sum_filter,hg]
    change (S.coeff d:ℂ) * root 5 ^ (d+a).val = _
    rw [Fin.val_add,← reduce_power (root_primitive (by decide : 0<5)).pow_eq_one,
      pow_add,mul_assoc]
  have hd := h 0
  rw [show univ.filter (fun i => tag i = 0) = {4,5} by decide,
    Finset.sum_pair (by decide), Fin.val_zero,pow_zero,mul_one] at hd
  refine ⟨e,fun i hi => ?_⟩
  have hs : univ.filter (fun j => tag j = tag i) = {i} ∧ (tag i).val = i.val+1 :=
    (by decide : ∀ i : Fin 6, i.val < 4 →
      univ.filter (fun j => tag j = tag i) = {i} ∧ (tag i).val = i.val+1) i hi
  have h' := h (tag i)
  rwa [hs.1,sum_singleton,← hd,hs.2] at h'

end Poly.DirectSix.Roots
