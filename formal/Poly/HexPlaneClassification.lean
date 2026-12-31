module

public import Poly.HexPlaneFamilies
public import Poly.HexPlaneThree

@[expose] public section

/-!
# Regular hexagon dissections by groups of congruent parallelograms

The necessity direction allows an arbitrary common parallelogram, arbitrary
real side lengths, and disconnected pieces. The constructions prove the
stronger, connected version with 60-degree parallelograms.
-/

noncomputable section
namespace Poly
open Set Hepta

namespace HexPlane

private theorem para_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    para a b = HexStrip.para 0 (E (a,0)) (E (0,b)) := by
  have e (x y : ℝ) : 0 + x • E (a,0) + y • E (0,b) = E (x*a,y*b) := by
    rw [zero_add,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x/a,⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx.2⟩,
      y/b,⟨div_nonneg hy.1 hb.le,(div_le_one hb).mpr hy.2⟩,
      by rw [e,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hb.ne']⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [e,mem_para]
    exact ⟨⟨mul_nonneg hx.1 ha.le,(mul_le_mul_of_nonneg_right hx.2 ha.le).trans_eq (one_mul _)⟩,
      ⟨mul_nonneg hy.1 hb.le,(mul_le_mul_of_nonneg_right hy.2 hb.le).trans_eq (one_mul _)⟩⟩

theorem Triple.parallelograms {P : Set ℂ} (h : Triple P) : Nonempty (Parallelograms P 3) := by
  obtain ⟨a,b,f,ha,hb,hf⟩ := h
  rw [para_eq ha hb] at hf
  have hu : E (a,0) ≠ 0 := by
    rw [ne_eq,E.map_eq_zero_iff]
    exact fun he => ha.ne' (congrArg Prod.fst he)
  refine ⟨0,E (a,0),E (0,b),hu,?_,f,hf⟩
  intro he
  obtain ⟨t,ht⟩ := (height_eq hu).mp (he.trans (map_zero _).symm)
  rw [zero_add,← map_smul] at ht
  exact hb.ne' (by simpa using congrArg Prod.snd (E.injective ht))

theorem ThreeDissection.unrestricted {k : ℕ} (h : ThreeDissection k) :
    ParaDissection k 3 := by
  obtain ⟨D,_,ht⟩ := h
  exact ⟨D,ht.parallelograms⟩

end HexPlane

namespace ParaDissection
variable {k r : ℕ}

theorem positive (h : ParaDissection k r) : 0 < k ∧ 0 < r := by
  obtain ⟨D,⟨S⟩⟩ := h
  exact HexArrows.positive (S.paving D)

/-- The divisibility obstruction in the last section of `hexagon/three.zh.md`.
In fact, oddness of k is not needed when k exceeds two. -/
theorem restriction (h : ParaDissection k r) (hk : 2 < k) (h3 : ¬ 3 ∣ k) :
    ∃ d s : ℕ, r = 3*d ∧ 0 < d ∧ 2 ≤ s ∧ s^2 ∣ k*d := by
  have hr := h.positive.2
  obtain ⟨D,⟨S⟩⟩ := h
  obtain ⟨p,q,hp,hq,_,_,he,hc⟩ := S.lengths D
  have hdiv : 3 ∣ r :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨d,rfl⟩ := hdiv
  have hd : k*d = p*q := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    (by rw [mul_left_comm]; exact he)
  have hs : 2 ≤ Nat.gcd p q := by
    have hpos := Nat.gcd_pos_of_pos_left q hp
    by_contra h
    have e : Nat.gcd p q = 1 := by omega
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hk) (hc e h3)
  refine ⟨d,Nat.gcd p q,rfl,by omega,hs,?_⟩
  rw [hd,pow_two]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- For a prime number of pieces greater than three, at least twelve
congruent parallelograms per piece are necessary. -/
theorem prime_lower_bound (h : ParaDissection k r) (hp : k.Prime) (hk : 3 < k) :
    12 ≤ r := by
  have h3 : ¬ 3 ∣ k := fun hd =>
    ((hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hk.ne)
  obtain ⟨d,s,rfl,hpos,hs,hd⟩ := h.restriction (by omega) h3
  by_cases h : k ∣ s
  · have hk' : k ∣ d := Nat.dvd_of_mul_dvd_mul_left hp.pos
      ((Nat.mul_dvd_mul h h).trans (by rwa [← pow_two]))
    have := Nat.le_of_dvd hpos hk'
    omega
  · have hc := hp.coprime_iff_not_dvd.mpr h
    have hsd := Nat.le_of_dvd hpos ((hc.pow_right 2).symm.dvd_of_dvd_mul_left hd)
    have h4 : 4 ≤ s^2 := Nat.pow_le_pow_left hs 2
    omega

end ParaDissection

/-- Complete classification for three congruent parallelograms per piece. -/
theorem hexagon_three_iff {k : ℕ} (hk : 0 < k) :
    ParaDissection k 3 ↔ k = 1 ∨ k = 2 ∨ 3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s^2 ∣ k := by
  refine ⟨fun h => ?_,fun h => (hexagon_three_sufficient hk h).unrestricted⟩
  by_cases h₁ : k = 1
  · exact .inl h₁
  by_cases h₂ : k = 2
  · exact .inr (.inl h₂)
  by_cases h₃ : 3 ∣ k
  · exact .inr (.inr (.inl h₃))
  obtain ⟨d,s,hd,_,hs,hsd⟩ := h.restriction (by omega) h₃
  rw [show d = 1 by omega,mul_one] at hsd
  exact .inr (.inr (.inr ⟨s,hs,hsd⟩))

/-- Every possible count has a witness with path-connected interior,
built from three congruent parallelograms of acute angle 60 degrees. -/
theorem hexagon_three_connected_iff {k : ℕ} :
    HexPlane.ThreeDissection k ↔ ParaDissection k 3 :=
  ⟨HexPlane.ThreeDissection.unrestricted,fun h =>
    hexagon_three_sufficient h.positive.1 ((hexagon_three_iff h.positive.1).mp h)⟩

end Poly
