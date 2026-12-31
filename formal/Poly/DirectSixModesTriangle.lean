module

public import Poly.DirectSixModesOrder

@[expose] public section

/-! Obstruction to an odd-order singular character. The two triangles
would either each contain the unique index of residue 2 modulo 3 or
neither could contain it. -/

noncomputable section
namespace Poly.DirectSix.Modes
open Hepta Finset

variable {m j k : ℕ}

private theorem incompatible (b : Fin 6 → ℕ) (hb : ∀ i, b i % 30 = exponents i)
    (e : (Fin 2 × Fin 3) ≃ Fin 6) (c : ℕ)
    (h : ∀ a l, b (e (a,l)) % 3 = (b (e (a,0)) + c*l.val) % 3) : False := by
  have unique (i) : b i % 3 = 2 ↔ i = 4 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 3∣30),hb]
    exact (by decide : ∀ i, exponents i % 3 = 2 ↔ i = 4) i
  by_cases hc : c%3 = 0
  · obtain ⟨⟨a,l⟩,hl⟩ := e.surjective 4
    have same (t) : b (e (a,t)) % 3 = b (e (a,0)) % 3 := by
      rw [h,Nat.add_mod,Nat.mul_mod,hc,zero_mul]
      simp
    have he (t) : e (a,t) = 4 := (unique _).mp
      ((same t).trans ((same l).symm.trans ((unique _).mpr hl)))
    have ht := congrArg Prod.snd (e.injective ((he 0).trans (he 1).symm))
    exact (by decide : (0:Fin 3) ≠ 1) ht
  have every (a) : ∃ t, e (a,t) = 4 := by
    by_contra! hne
    have hn (l) := mt (unique _).mp (hne l)
    have h₀ := hn 0
    have h₁ := hn 1
    have h₂ := hn 2
    rw [h,show (1:Fin 3).val = 1 by rfl,mul_one] at h₁
    rw [h,show (2:Fin 3).val = 2 by rfl] at h₂
    rw [Nat.add_mod] at h₁
    rw [Nat.add_mod,Nat.mul_mod,show 2%3=2 by decide] at h₂
    rcases (show c%3=1 ∨ c%3=2 by omega) with hc'|hc' <;>
      rcases (show b (e (a,0))%3=0 ∨ b (e (a,0))%3=1 by omega) with h'|h' <;>
        simp [hc',h'] at h₁ h₂
  obtain ⟨l,hl⟩ := every 0
  obtain ⟨t,ht⟩ := every 1
  have ht' := congrArg Prod.fst (e.injective (hl.trans ht.symm))
  exact (by decide : (0:Fin 2) ≠ 1) ht'

private theorem no_triangle (hT : Triangles) {z : ℂ} {q : ℕ} (hz : IsPrimitiveRoot z q)
    (hq : Odd q) (b : Fin 6 → ℕ) (hb : ∀ i, b i % 30 = exponents i) :
    ∑ i, z ^ b i ≠ 0 := by
  have hq' : 0<q := by obtain ⟨r,hr⟩ := hq; omega
  let : NeZero q := ⟨hq'.ne'⟩
  intro hs
  have hx (i) : (z ^ b i) ^ q = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  obtain ⟨hd,e,he⟩ := hT hq _ hx hs
  have hr : root 3 ^ q = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((root_primitive (by decide : 0<3)).eq_orderOf ▸ hd)
  obtain ⟨c,_,hc⟩ := hz.eq_pow_of_pow_eq_one hr
  apply incompatible b hb e c
  intro a l
  have h := he a l
  rw [← hc,← pow_mul,← pow_add] at h
  exact Nat.ModEq.of_dvd hd (pow_mod hz hq' h)

theorem even_regular (hT : Triangles) (hj : Odd j)
    (hp : IsPrimitiveRoot (root m ^ j) 30) (hk : Even k)
    (b : Fin 6 → ℕ) (hb : ∀ i, b i % 30 = exponents i) :
    ∑ i, (root m ^ b i)^k ≠ 0 := by
  have he : (root m ^ k) ^ (15*j) = 1 := by
    obtain ⟨d,hd⟩ := even_iff_two_dvd.mp hk
    rw [← pow_mul,hd,show 2*d*(15*j) = j*30*d by ring,pow_mul,pow_mul,hp.pow_eq_one,one_pow]
  have hq := ((by decide : Odd 15).mul hj).of_dvd_nat (orderOf_dvd_iff_pow_eq_one.mpr he)
  have h := no_triangle hT (IsPrimitiveRoot.orderOf _) hq b hb
  simpa only [← pow_mul,mul_comm k] using h

end Poly.DirectSix.Modes
