module
public import Hepta.OddGuard

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

def count (b : Bool) := (univ.filter fun i => (F.P i).rev=b).card

theorem sizes : F.count false + F.count true = 3 := by
  have e : (univ.filter fun i => (F.P i).rev=false)ᶜ = univ.filter fun i => (F.P i).rev=true := by
    ext i
    simp
  rw [count,count,← e,card_add_card_compl,Fintype.card_fin]

theorem same_component (hd : F.h ∣ j) (b) :
    F.component j b = F.count b * ((F.u 0 ^ j:Circle):ℂ) := by
  rw [component,← sum_filter]
  simp_rw [← Circle.coe_pow,← F.flat.mp hd,sum_const,nsmul_eq_mul,count]

theorem unequal (z : Circle) {p q : ℕ} (h : p+q=3) :
    ¬ bal (p*(z:ℂ)) (q*(z:ℂ)) := by
  intro he
  have hn : (p:ℂ) ≠ (q:ℂ) := by exact_mod_cast (show p≠q by omega)
  have ha : (p:ℂ)+q = 3 := by exact_mod_cast h
  have hz : (z:ℂ)*conj (z:ℂ) = 1 := by
    rw [← inv_eq_conj (Circle.norm_coe z),mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  rw [bal,map_mul,map_mul,map_natCast,map_natCast] at he
  have eq : ((p:ℂ)-q)*((z:ℂ)+conj (z:ℂ)+3)=0 := by
    linear_combination he - ((p:ℂ)^2-(q:ℂ)^2)*hz - ((p:ℂ)-q)*ha
  have he' := congrArg Complex.re ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hn))
  norm_num at he'
  linarith [(abs_le.mp ((abs_re_le_norm (z:ℂ)).trans_eq (Circle.norm_coe z))).1]

theorem no_flat (hs : F.D.Sing j) : ¬F.h ∣ j := by
  intro hd
  have e := F.singular.mp hs
  rw [F.same_component hd,F.same_component hd] at e
  exact unequal _ F.sizes e

theorem odd_guard (hs : F.D.Sing j) (ho : Odd j) : ¬F.h ∣ j*14 := by
  by_cases he : F.D.Sing (7*j)
  · have ht := F.apart (F.match_odd he ho)
    rwa [show 7*j*2=j*14 by omega] at ht
  exact F.no_flat_peak hs he

theorem no_triplet {l} (hs : F.D.Sing j) (h : 7 ∣ j) (hl : Odd l) (he : j = l+1)
    (h₁ : F.D.Sing l) (h₂ : F.D.Sing (l+2)) : False := by
  have hd := F.small_flank_pair hl h₁ h₂
  have h₃ : ¬ 3 ∣ l := fun h₃ => F.odd_guard h₁ hl (hd.trans (by omega))
  have h₄ : ¬ 3 ∣ l+2 := fun h₄ => F.odd_guard h₂ (hl.add_even (by decide)) (hd.trans (by omega))
  rw [Nat.odd_iff] at hl
  have h₅ : l%3=2 := by
    have hm := Nat.mod_lt l (show 0<3 by decide)
    by_contra! h'
    apply h₄
    exact ⟨l/3+1,by omega⟩
  have h₆ : 6 ∣ j := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
    (by omega) (by omega)
  have h₇ : 42 ∣ j := (by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h₆ h
  exact F.no_flat hs (hd.trans h₇)

/-- The two odd neighbours cannot both be singular. -/
theorem agrees_seven (hs : F.D.Sing j) (h : 7 ∣ j) : F.D.agrees j := by
  by_contra hn
  obtain ⟨l,hl,he,h₁,h₂⟩ := F.flank hs h hn
  exact F.no_triplet hs h hl he h₁ h₂

end Hepta.Mirror.Frame

