module

public import Poly.DirectSixRootsBase

@[expose] public section

/-! Splitting the six unit roots into classes at a prime divisor of
their common period. A proper vanishing class would contradict the
nonvanishing n-th power sum. -/

noncomputable section
namespace Poly.DirectSix.Roots
open Hepta Finset Modes

variable {n p t : ℕ} {u : Fin 6 → ℂ} {z : ℂ}

structure Split (u : Fin 6 → ℂ) (p t : ℕ) (z : ℂ) where
  a : Fin 6 → Fin p
  w : Fin 6 → ℂ
  pos : 0<t
  power : ∀ i, w i^t = 1
  form : ∀ i, u i = w i * z ^ (a i).val

namespace Split

theorem exists_of (ht : 0<t) (hp : Nat.Prime p) (hz : IsPrimitiveRoot (z^t) p)
    (hu : ∀ i, u i^(p*t)=1) : Nonempty (Split u p t z) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hx (i) : (u i ^ t)^p = 1 := by rw [← pow_mul,mul_comm,hu]
  choose k hk he using fun i => hz.eq_pow_of_pow_eq_one (hx i)
  let w (i) := u i / z ^ k i
  have hz' : z ^ t ≠ 0 := hz.ne_zero hp.ne_zero
  have h (i) : w i ^ t = 1 := by
    unfold w
    rw [div_pow,← pow_mul,mul_comm,pow_mul,← he,div_self (pow_ne_zero _ hz')]
  have hz0 : z ≠ 0 := by intro e; rw [e,zero_pow ht.ne'] at hz'; contradiction
  refine ⟨⟨fun i => ⟨k i,hk i⟩,w,ht,h,fun i => ?_⟩⟩
  exact (div_mul_cancel₀ _ (pow_ne_zero _ hz0)).symm

variable (S : Split u p t z)

def field (i : Fin 6) : Cyc t := ⟨S.w i,mem_cyc S.pos (S.power i)⟩

def coeff (a : Fin p) : Cyc t := ∑ i ∈ univ.filter (fun i => S.a i = a), S.field i

theorem grouped (a : Fin p) :
    ∑ i ∈ univ.filter (fun i => S.a i = a), u i = S.coeff a • (z ^ a.val) := by
  rw [coeff,sum_smul]
  apply sum_congr rfl
  intro i hi
  rw [S.form,(mem_filter.mp hi).2]
  rfl

theorem equation (hs : ∑ i, u i = 0) :
    ∑ a, S.coeff a • (z ^ a.val) = 0 := by
  simp_rw [← S.grouped]
  rw [sum_fiberwise,hs]

theorem base_ne (ho : Odd n) (h3 : ¬3∣n) (hu : ∀ i, ‖u i‖ = 1)
    (h0 : u 0 = 1) (hs : ∑ i, u i = 0) (hn : ∑ i, u i ^ n ≠ 0)
    (ht : 0<t) (hl : t < period u) : S.coeff (S.a 0) ≠ 0 := by
  intro hc
  have he := S.grouped (S.a 0)
  rw [hc,zero_smul] at he
  have hh := indecomposable ho h3 u hu hs hn _ he ⟨0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hd : period u ∣ t := by
    apply Finset.lcm_dvd_iff.mpr
    intro i hi
    have ha : S.a i = S.a 0 := (mem_filter.mp (show i ∈ univ.filter
      (fun j => S.a j = S.a 0) by rw [hh]; exact hi)).2
    have he (k) : u k ^ t = (z ^ (S.a k).val)^t := by rw [S.form,mul_pow,S.power,one_mul]
    exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [he,ha,← he,h0,one_pow])
  exact hl.not_ge (Nat.le_of_dvd ht hd)

theorem onto (h : ∀ a b, S.coeff a = S.coeff b) (h0 : S.coeff (S.a 0) ≠ 0) :
    Function.Surjective S.a := by
  intro j
  by_contra! hn
  apply h0
  rw [h _ j,coeff]
  exact sum_eq_zero fun i hi => (hn i (mem_filter.mp hi).2).elim

end Split

theorem five_classes (ho : Odd n) (h3 : ¬3∣n) (hu : ∀ i, ‖u i‖ = 1)
    (h0 : u 0 = 1) (hs : ∑ i, u i = 0) (hn : ∑ i, u i ^ n ≠ 0)
    (hm : 0 < period u) (hp : Nat.Prime p) (hl : 5≤p) (he : period u = p*t) :
    p = 5 ∧ ∃ S : Split u p t (root p), Function.Surjective S.a ∧
      ∀ a b, S.coeff a = S.coeff b := by
  have ht : 0<t := Nat.pos_of_ne_zero (by rintro rfl; simp [he] at hm)
  have hl' : t < period u := by rw [he]; exact lt_mul_of_one_lt_left ht hp.one_lt
  have hw (i) : u i ^ (p*t) = 1 := by rw [← he]; exact period_power u i
  have hpt : ¬p∣t := by
    intro hd
    have hz : IsPrimitiveRoot (root (p*t)^t) p :=
      (root_primitive (Nat.mul_pos hp.pos ht)).pow (by omega) (mul_comm _ _)
    obtain ⟨S⟩ := Split.exists_of ht hp hz hw
    exact S.base_ne ho h3 hu h0 hs hn ht hl' (pt_coeff hp ht hd S.coeff (S.equation hs) _)
  have hz := (root_primitive hp.pos).pow_of_coprime t (hp.coprime_iff_not_dvd.mpr hpt).symm
  obtain ⟨S⟩ := Split.exists_of ht hp hz hw
  have hc := p_coeff hp ht hpt S.coeff (S.equation hs)
  have hs' := S.onto hc (S.base_ne ho h3 hu h0 hs hn ht hl')
  have h6 := Fintype.card_le_of_surjective _ hs'
  simp only [Fintype.card_fin] at h6
  have hne : p ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hp
  exact ⟨by omega,S,hs',hc⟩

end Poly.DirectSix.Roots
