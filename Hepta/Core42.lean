module
public import Hepta.Labels

/-! At period 42, one of the first two frequencies is forced.  This statement
also applies when the true period is 21. -/

@[expose] public section
noncomputable section
namespace Hepta
open Num Gr Finset

namespace Num

theorem odd_size_signs {ι : Type*} {s t : Finset ι} {f : ι → ℂ}
    (hc : s.card + t.card = 5) (hf : ∀ i, f i ^ 2 = 1) :
    sqSum s f ≠ sqSum t f := by
  let u (i) : ℤ := if f i = 1 then 1 else -1
  have hu (i) : (u i : ℂ) = f i := by
    rcases sq_eq_one_iff.mp (hf i) with h|h <;> norm_num [u,h]
  have hv (i) : (f i)⁻¹ = f i := by
    rcases sq_eq_one_iff.mp (hf i) with h|h <;> simp [h]
  have hw (i) : (u i : ZMod 2) = 1 := by
    unfold u; split <;> norm_num; decide
  intro h
  simp only [sqSum,hv] at h
  have hh : (∑ i ∈ s, u i)^2 = (∑ i ∈ t, u i)^2 := by
    apply Int.cast_injective (α := ℂ)
    simpa only [Int.cast_pow,Int.cast_mul,Int.cast_sum,hu,pow_two] using h
  have he := congrArg (Int.castRingHom (ZMod 2)) hh
  simp only [map_pow,map_sum,eq_intCast,hw,sum_const,nsmul_eq_mul,mul_one] at he
  have hm := congrArg (Nat.cast (R := ZMod 2)) hc
  rw [Nat.cast_add] at hm
  exact (show ∀ x y : ZMod 2, x + y = 5 → x^2 ≠ y^2 by decide) _ _ hm he

theorem no_fourteen {ι : Type*} {s t : Finset ι} {f : ι → ℂ}
    (hc : s.card + t.card = 5) (hs : s.Nonempty) (ht : t.Nonempty)
    (hf : ∀ i, f i ^ 14 = 1) : sqSum s f ≠ sqSum t f := by
  intro h
  obtain ⟨a,ha,he⟩ := lift_values (by decide : 0 < 14) hf
  have := cyc_ext (by decide : 0 < 14)
  have := IsCyclotomicExtension.finiteDimensional {14} ℚ (Cyc 14)
  have h₀ : sqSum s a = sqSum t a := Subtype.ext (by simpa [sqSum,he] using h)
  have h₁ := (lift_or_four (by decide : 0 < 14) (by decide) ha hc hs ht h₀).resolve_right (by decide)
  apply odd_size_signs (f := raise f 7) hc
  · intro i; rw [raise,← pow_mul]; exact hf i
  rw [← sq_equiv he,← sq_equiv he,h₁]

end Num

namespace Diagram
variable {g : Fin 5 → Placement} {L : Layout 7} {k : ℕ} (D : Diagram g 42)

theorem sing_three (hg : L.realizes g) (h : D.Sing k) : ¬ 3 ∣ k := by
  rintro ⟨j,rfl⟩
  apply no_fourteen (s := part g false) (t := part g true) (f := raise D.values (3*j))
    (part_card g false) (card_pos.mp (part_pos hg _)) (card_pos.mp (part_pos hg _)) _ h
  intro i
  rw [raise,← pow_mul,show 3*j*14 = 42*j by ring,pow_mul,D.val_pow,one_pow]

theorem double_odd (hg : L.realizes g) (h : D.Double k) : Odd k := by
  by_contra h'
  obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h')
  obtain ⟨b,hb|hb⟩ := larger hg
  · have ht : (part g (!b)).card = 2 := by have := part_card g b; omega
    obtain ⟨u,v,huv,ht⟩ := card_eq_two.mp ht
    have he := D.sum_zero h (!b)
    simp [sumAt,ht,huv] at he
    have hn := congrArg (fun z : ℂ => z^21) (eq_neg_of_add_eq_zero_left he)
    have hp (i) : (D.values i ^ (2*j)) ^ 21 = 1 := by
      rw [← pow_mul,show 2*j*21=42*j by ring,pow_mul,D.val_pow,one_pow]
    rw [(by decide : Odd 21).neg_pow,hp,hp] at hn
    norm_num at hn
  · exact D.no_double_four hb _ h

theorem first_or_second (hg : L.realizes g) : D.Sing 1 ∨ D.Sing 2 := by
  by_contra! hn
  have hh (j : Fin 42) (hj : D.Sing j.val) : 7 ∣ j.val := by
    by_contra hh
    have he : j.val.Coprime 42 ∨
        (2 ∣ j.val ∧ (j.val/2).Coprime 21) :=
      (show ∀ i : Fin 42, ¬3 ∣ i.val → ¬7 ∣ i.val →
        i.val.Coprime 42 ∨ (2 ∣ i.val ∧ (i.val/2).Coprime 21) by decide) j (D.sing_three hg hj) hh
    rcases he with he|⟨ha,hb⟩
    · apply hn.1
      simpa only [Sing,raise,pow_one,sqSum] using
        (pull_coprime (by decide : 0 < 42) he D.val_pow hj)
    · apply hn.2
      have hp (i) : raise D.values 2 i ^ 21 = 1 := by rw [raise,← pow_mul]; exact D.val_pow i
      apply pull_coprime (by decide : 0 < 21) hb hp
      simpa only [Sing,sqSum,raise,← pow_mul,Nat.mul_div_cancel' ha] using hj
  have hb := D.upper ({7,14,28,35} : Finset (Fin 42)) ({7,35} : Finset (Fin 42))
    (fun j hj => by
      have := D.sing_three hg hj
      have := hh j hj
      simp only [mem_insert,mem_singleton]; omega)
    (fun j hj => by
      have hs : D.Sing j.val := by rw [sing_iff,hj.1,hj.2]
      have := hh j hs
      have := D.sing_three hg hs
      have ha := D.double_odd hg hj
      rw [Nat.odd_iff] at ha
      simp only [mem_insert,mem_singleton]; omega)
  have h₆ : nullity (D.angular ℂ) ≤ 6 := hb.trans (by decide)
  have h₈ := D.four_modes hg (by decide)
  rw [show Nat.totient 42 = 12 by decide] at h₈
  omega

end Diagram
end Hepta
