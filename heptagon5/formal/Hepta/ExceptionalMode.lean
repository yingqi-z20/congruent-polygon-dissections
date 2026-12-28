module
public import Hepta.Order28

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Num Gr Finset

variable {L : Layout 7} {g : Fin 5 → Placement} {m k j : ℕ} {b : Bool} (D : Diagram g m)

def Peak (b : Bool) (k : ℕ) := Exceptional (part g b) (part g (!b)) (raise D.values k)

theorem choice (hm : 0 < m) (hg : L.realizes g) :
    ∃ k, D.Sing k ∧ (variation L ≠ 0 → Odd k) := by
  obtain ⟨k,hk,ho⟩ := singular_mode hg
  refine ⟨k,(D.sing_wave hm flat k).mp hk,fun h => ?_⟩
  by_contra hn
  have he := ho h
  rw [(Nat.not_odd_iff_even.mp hn).neg_one_pow] at he
  have hi := congrArg evalOne he
  norm_num at hi

theorem peak (hm : 0 < m) (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (h3 : ¬3 ∣ m) (hc : D.Centered) (hs : (part g b).card = 3 ∨ (part g b).card = 4)
    (h : D.Sing k) (ho : variation L ≠ 0 → Odd k) : D.Peak b k := by
  have ht (i) : raise D.values k i ^ m = 1 := by rw [raise,pow_right_comm,D.val_pow,one_pow]
  have h₁ (c) : ∃ i ∈ part g c, raise D.values k i = 1 := by
    obtain ⟨i,hi,hv⟩ := hc c
    exact ⟨i,hi,by rw [raise,hv,one_pow]⟩
  refine exceptional hm h3 ht hs (part_card g b) ?_ (h₁ b) (h₁ (!b))
    ((D.sing_at (b := b)).mp h) ?_
  · intro i
    cases b <;> cases hv : (g i).rev <;> simp [hv]
  intro h'
  have hd (d) : det g (wave d (k*7)) = 0 := by
    rw [D.sing_wave hm,D.sing_at (b := b)]
    simpa only [sqSum,raise,pow_mul] using h'
  have hp := D.has_period (l := m) (by
    intro c i _ j _
    rw [D.val_pow,D.val_pow])
  exact h3 (Layout.balanced_three he hp hm (balance_of_mode hg (fun hv => (ho hv).neg_one_pow) hd))

theorem peak_order (hm : 0 < m) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (h : D.Peak b k) : atOrder m k = 28 := by
  apply Nat.dvd_antisymm _ (h.order (D.at_pow hm k))
  apply D.order_dvd hm he hu
  apply same_both (b := b)
  · exact SamePower.mul (k := 7) (fun i hi j hj => (h.seven i hi).trans (h.seven j hj).symm) 4
  · exact SamePower.mul (k := 4) (fun i hi j hj => (h.four i hi).trans (h.four j hj).symm) 7

theorem odd_peak (hm : 0 < m) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (h : D.Peak b k) (hk : Odd k) :
    ∃ q, m = 4*q ∧ Odd q ∧ ∀ i ∈ part g b, D.values i ^ q = 1 := by
  have ht := D.peak_order hm he hu h
  have hd := at_period hm k
  have hw := (at_dvd hm).mp (dvd_refl (atOrder m k))
  rw [ht] at hd hw
  obtain ⟨t,hq⟩ := hd
  rw [hq,mul_comm k] at hw
  have hp := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 28) hw
  have ho : Odd t := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp e).trans hp))
  refine ⟨7*t,by omega,(show Odd 7 by decide).mul ho,fun i hi => ?_⟩
  have hc : Nat.Coprime 4 k := (Nat.coprime_two_left.mpr hk).pow_left 2
  apply coprime_one hc
  · rw [← pow_mul,show 7*t*4 = m by omega,D.val_pow]
  · have hs := h.seven i hi
    rw [raise] at hs
    rw [pow_right_comm,pow_mul,hs,one_pow]

theorem even_mode (hm : 0 < m) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (h3 : ¬3 ∣ m) (h : D.Peak b k) (hk : Odd k)
    (hj : Even j) (hs : D.Sing j) : atOrder m j = 5 := by
  obtain ⟨q,hq,ho,ha⟩ := D.odd_peak hm he hu h hk
  have hf (i) : raise D.values j i ^ (2*q) = 1 := by
    obtain ⟨u,hu⟩ := even_iff_two_dvd.mp hj
    rw [raise,hu,← pow_mul,show 2*u*(2*q) = 4*q*u by ring,← hq,pow_mul,D.val_pow,one_pow]
  have hf' (i) (hi : i ∈ part g b) : raise D.values j i ^ q = 1 := by
    rw [raise,pow_right_comm,ha i hi,one_pow]
  have hq' : ¬3 ∣ q := fun e => h3 (hq.symm ▸ dvd_mul_of_dvd_right e 4)
  obtain ⟨h₁,h₂⟩ := five_only h.size h.two ho hf hf' (.inl hq') ((D.sing_at (b := b)).mp hs)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
    (D.order_dvd hm he hu (same_both h₁ h₂))).resolve_left (D.not_one hm hs)

end Hepta.Diagram

