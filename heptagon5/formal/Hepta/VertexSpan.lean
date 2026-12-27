module
public import Hepta.Origin

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset

namespace ModFive
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem sign_change {m : ℕ} (p : ℂ →+ ℂ) :
    test p (amplitudes (2*m) p 0) (plus ∘ negView) =
      test p (amplitudes (2*m) p 0) plus := by
  let f := fun v => amplitudes (2*m) p 0 v * project p (plus v)
  have h (v) : amplitudes (2*m) p 0 v = amplitudes (2*m) p 0 (negView v) := by
    simp [amplitudes,band,negView,pow_mul]
  exact Eq.trans (congrArg (fun a : View → R => ∑ᶠ v, a v)
    (funext (fun v => congrArg (· * project p (plus (negView v))) (h v))))
    (show (∑ᶠ v, f (negView v)) = ∑ᶠ v, f v from finsum_comp_equiv negView)

theorem odd_seven {p : ℂ →+ ℂ}
    (h : ∀ j : ℕ, p (root 7 ^ j) = p 1 ∨ p (root 7 ^ j) = -p 1) :
    ∀ j : ℕ, p (root 7 ^ j) = 0 := by
  let P := fun j : ℕ => p (root 7 ^ j) = p 1
  have e (j) : p (root 7 ^ j) = if P j then p 1 else -p 1 := by
    split_ifs with h'
    · exact h'
    · exact (h j).resolve_left h'
  have hs := congrArg p ((root_primitive (by decide : 0 < 7)).geom_sum_eq_zero (by decide))
  rw [map_sum, map_zero] at hs
  simp_rw [e] at hs
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_neg,← sub_eq_add_neg,
    ← sub_mul] at hs
  have hc := card_filter_add_card_filter_not (s := range 7) P
  rw [card_range] at hc
  have h1 : p 1 = 0 := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr
    (fun he => by have e' := (Nat.cast_inj (R := ℂ)).mp he; rw [← e'] at hc; exact (by decide : ¬Even 7) ⟨_, hc.symm⟩))
  intro j
  simp [e j,h1]

variable {g : Fin 5 → Placement} {m : ℕ} {p : ℂ →+ ℂ} {L : Layout 7}



theorem odd_negative (hm : Odd m) (p : ℂ →+ ℂ) (c : ℂ) :
    test p (amplitudes m p c) (plus ∘ negView) = 0 := by
  have h (v : View) : amplitudes m p c v * project p (plus (negView v)) = 0 := by
    by_cases he : band m v
    · have hv : (-(v.2:ℂ)) ^ 7 ≠ 1 := by
        intro eq
        have hh := congrArg (fun z : ℂ => z ^ m) eq
        change ((-(v.2:ℂ)) ^ 7) ^ m = (1 : ℂ) ^ m at hh
        change (v.2 : ℂ) ^ m = 1 at he
        rw [← pow_mul, mul_comm, pow_mul, hm.neg_pow, he, one_pow] at hh
        norm_num at hh
      simp [plus,negView,hit,hv]
    · simp [amplitudes,he]
  simp only [test,comp_apply,h,finsum_zero]

/-- Include arbitrary changes of origin for groups of odd order.
When the common target point is zero the order is unrestricted. -/
theorem vertices (hg : L.realizes g) (hu : ∀ i, (g i).u ^ m = 1)
    {c d : ℂ} (hc : c = 0 ∨ Odd m)
    (ht : ∀ i v, band m v → p (vect v ((g i).atPt d - c)) = 0) :
    ∀ j : ℕ, p (root 7 ^ j) = 0 := by
  have h := fits_amp hu ht
  have ha := active_amp m p c
  apply odd_seven
  intro j
  rcases pair hg h j with e|e
  · exact .inl e
  right
  have hs : Y (p (root 7 ^ j) + p 1) ≠ 0 :=
    fun hh => by have := congrArg aug hh; simp at this
  by_cases ho : Odd m
  · rw [odd_negative ho] at e
    exact (mul_ne_zero hs ha e).elim
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp ho
  have hd : m = 2*k := by omega
  have h0 := hc.resolve_right ho
  rw [hd, h0,sign_change] at e
  rw [hd,h0] at ha
  exact eq_neg_of_add_eq_zero_left (Y_inj ((mul_right_cancel₀ ha
    (e.trans (one_mul _).symm)).trans Y_zero.symm))

end ModFive

open ModFive

def displacementSet (g : Fin 5 → Placement) (m : ℕ) (c d : ℂ) :=
  {z : ℂ | ∃ (i : Fin 5) (v : View), band m v ∧ z = vect v ((g i).atPt d - c)}

theorem Layout.vertices_in_span {L : Layout 7} {g : Fin 5 → Placement}
    {m : ℕ} (hg : L.realizes g) (hu : ∀ i, (g i).u ^ m = 1)
    {c d : ℂ} (hc : c = 0 ∨ Odd m) (j : ℕ) :
    root 7 ^ j ∈ Submodule.span ℚ (displacementSet g m c d) := by
  let V := Submodule.span ℚ (displacementSet g m c d)
  by_contra hn
  have hv : V.mkQ (root 7 ^ j) ≠ 0 := fun e => hn ((Submodule.Quotient.mk_eq_zero V).mp e)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hv
  let p : ℂ →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom.comp (f.comp V.mkQ).toAddMonoidHom
  have he (z) : p z = (f (V.mkQ z):ℂ) := by simp [p]
  have ht (i : Fin 5) (v) (h : band m v) : p (vect v ((g i).atPt d - c)) = 0 := by
    have e : V.mkQ (vect v ((g i).atPt d - c)) = 0 :=
      (Submodule.Quotient.mk_eq_zero V).mpr (Submodule.subset_span ⟨i,v,h,rfl⟩)
    rw [he,e,map_zero,Rat.cast_zero]
  have h := vertices hg hu hc ht j
  rw [he,Rat.cast_eq_zero] at h
  exact hf h

end Hepta
