module

public import Poly.DirectSixNarrow
public import Poly.DirectSixAngular

@[expose] public section

/-! Reduction of the angle-normalized direct case to two pentagon ranks. -/

noncomputable section
namespace Poly.DirectSix
open Hepta

namespace Angular

/-- In the residue pattern of §2 the converse holds as well.
Every order-30 character is singular. -/
theorem singular_iff {m : ℕ} (b : Fin 6 → ℕ) (he : ∀ i, b i % 30 = exponents i)
    (hs : ∀ j : ℕ, (∑ i, (root m ^ b i) ^ j = 0) → orderOf (root m ^ j) = 30)
    (j : Fin m) : phase m b j = 0 ↔ IsPrimitiveRoot (root m ^ j.val) 30 := by
  refine ⟨fun h => IsPrimitiveRoot.iff_orderOf.mpr (hs _ h),fun h => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl ?_) (sum_exceptional h)
  intro i _
  rw [← pow_mul,mul_comm,pow_mul,reduce_power h.pow_eq_one,he]

open Classical in
theorem singular_exact {m : ℕ} (hm : 0<m) (h30 : 30∣m) (b : Fin 6 → ℕ)
    (he : ∀ i, b i % 30 = exponents i)
    (hs : ∀ j : ℕ, (∑ i, (root m ^ b i) ^ j = 0) → orderOf (root m ^ j) = 30) :
    Fintype.card {j : Fin m // phase m b j = 0} = 8 := by
  let : NeZero m := ⟨hm.ne'⟩
  let Y := {j : Fin m // phase m b j = 0}
  have hz (j : Y) : root m ^ j.val.val ∈ primitiveRoots 30 ℂ :=
    (mem_primitiveRoots (by decide)).mpr ((singular_iff b he hs _).mp j.property)
  let f : Y → ↥(primitiveRoots 30 ℂ) := fun j => ⟨_,hz j⟩
  have hf : Function.Surjective f := by
    intro z
    have hp := (mem_primitiveRoots (by decide : 0<30)).mp z.property
    have hm' : z.val ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp (hp.eq_orderOf ▸ h30)
    obtain ⟨j,hj,hz'⟩ := (root_primitive hm).eq_pow_of_pow_eq_one hm'
    refine ⟨⟨⟨j,hj⟩,(singular_iff b he hs _).mpr ?_⟩,Subtype.ext hz'⟩
    exact hz'.symm ▸ hp
  have hc := Fintype.card_le_of_surjective _ hf
  rw [Fintype.card_coe,(root_primitive (by decide : 0 < 30)).card_primitiveRoots,
    show Nat.totient 30 = 8 by decide] at hc
  exact Nat.le_antisymm (singular_count hm b hs) hc

end Angular

abbrev Case30 : Prop :=
  ∀ (D : Dissection 5 6) (η : ℂ) (t : Fin 6 → ℂ), IsPrimitiveRoot η 30 →
    (∀ i z, D.f i z = η ^ (exponents i) * z + t i) →
    directRank 30 η exponents t ≤ 26 → False

abbrev Case60 : Prop :=
  ∀ (D : Dissection 5 6) (η : ℂ) (b : Fin 6 → ℕ) (t : Fin 6 → ℂ), IsPrimitiveRoot η 60 →
    (∀ i, b i < 60) → (∀ i, b i % 30 = exponents i) → b 5 = 25 →
    (∀ i z, D.f i z = η ^ (b i) * z + t i) → (∑ i, (η ^ b i) ^ 15) ≠ 0 →
    directRank 60 η b t ≤ 52 → False

theorem normalized_impossible (c30 : Case30) (c60 : Case60) {n m : ℕ}
    (D : Dissection n 6) (hn : 5≤n) (ho : Odd n) (h3 : ¬3∣n) (h5 : 5∣n)
    (hm : 0<m) (h30 : 30∣m) (b : Fin 6 → ℕ) (t : Fin 6 → ℂ)
    (hf : ∀ i z, D.f i z = root m ^ b i * z + t i)
    (hb : ∀ i, b i < m) (he : ∀ i, b i % 30 = exponents i) (h25 : b 5 = 25)
    (hs : ∀ j : ℕ, (∑ i, (root m ^ b i) ^ j = 0) → orderOf (root m ^ j) = 30) :
    False := by
  have hu := height_bound D hn h3 hm b t hf
  have hl := angular_lower hm h30 b t hs
  obtain ⟨rfl, ⟨rfl,hk⟩|⟨rfl,hk⟩⟩ := narrow hn ho h3 h5 hm h30 _ hl hu
  · have hx : b = exponents := funext fun i => (Nat.mod_eq_of_lt (hb i)).symm.trans (he i)
    subst b
    exact c30 D _ t (root_primitive hm) hf hk
  · have h15 : (∑ i, (root 60 ^ b i) ^ 15) ≠ 0 := by
      intro h
      have hp := (root_primitive hm).pow_of_dvd (by decide : 15 ≠ 0) (by decide)
      exact (by decide : 60/15 ≠ 30) (hp.eq_orderOf.trans (hs 15 h))
    exact c60 D _ b t (root_primitive hm) hb he h25 hf h15 hk

end Poly.DirectSix
