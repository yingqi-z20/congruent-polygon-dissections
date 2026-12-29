module
public import Hepta.PetalCycle
public import Hepta.Petal3_00
public import Hepta.Petal3_01
public import Hepta.Petal3_02
public import Hepta.Petal3_03
public import Hepta.Petal3_04
public import Hepta.Petal3_05
public import Hepta.Petal3_06
public import Hepta.Petal3_07

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

theorem all_three (i : ℕ) (hi : i ≤ 7) : Block ⟨3,14,i⟩ := by
  interval_cases i
  · exact blocked3_00
  · exact blocked3_01
  · exact blocked3_02
  · exact blocked3_03
  · exact blocked3_04
  · exact blocked3_05
  · exact blocked3_06
  · exact blocked3_07

theorem thirds (i : ℕ) :
    folded i ≤ 7 ∨ folded (14+i) ≤ 7 ∨ folded (14+(14+i)) ≤ 7 := by
  unfold folded
  split_ifs <;> omega

variable {L : Layout 7} {ρ : ℂ}

theorem no_oriented (h : Compass ρ) (i : ℕ) (F : Fan L 3) (hr : F.rev=false)
    (he : F.η=ρ^14) (hg : ∀ x, F.g x = F.g 0 + ρ^i*x) : False := by
  have main (j : ℕ) (hj : folded j ≤ 7) (G : Fan L 3) (he' : G.η=ρ^14)
      (hg' : ∀ x, G.g x = G.g 0+ρ^j*x) : False :=
    rule_out (a:=14) (i:=j) (L:=L) h (.inr rfl) (by decide) (all_three _ hj) ⟨G,he',hg'⟩
  have h₁ := F.cycle_slope hr hg
  rw [he,← pow_add] at h₁
  have h₂ := (F.cycle hr).cycle_slope rfl h₁
  rw [show (F.cycle hr).η = ρ^14 from he,← pow_add] at h₂
  rcases thirds i with hi|hi|hi
  · exact main _ hi F he hg
  · exact main _ hi (F.cycle hr) he h₁
  · exact main _ hi ((F.cycle hr).cycle rfl) he h₂

theorem no_three {u : ℂ} (hu : u^42=1) (F : Fan L 3) (hr : F.rev=false)
    (he : IsPrimitiveRoot F.η 3) (hg : ∀ x, F.g x = F.g 0 + u*x) : False := by
  obtain ⟨ρ,h,hρ⟩ : ∃ ρ : ℂ, Compass ρ ∧ IsPrimitiveRoot ρ 42 :=
    ⟨root 42,⟨root_primitive (by decide),isolating⟩,root_primitive (by decide)⟩
  obtain ⟨i,_,rfl⟩ := hρ.eq_pow_of_pow_eq_one hu
  have hf : IsPrimitiveRoot (ρ^14) 3 := hρ.pow (by decide) (by decide)
  obtain ⟨k,hk,hk'⟩ := hf.eq_pow_of_pow_eq_one F.cyc
  have hk0 : k ≠ 0 := by
    intro ht
    apply he.ne_one (by decide)
    rw [← hk',ht,pow_zero]
  have hh : k=1 ∨ k=2 := by omega
  rcases hh with rfl|rfl
  · rw [pow_one] at hk'
    exact no_oriented h i F hr hk'.symm hg
  · have ho : F.other.η = ρ^14 := by
      change conj F.η = _
      rw [← hk',← pow_mul,← h.reverse 14 (14*2) rfl]
    exact no_oriented h i F.other hr ho hg

end Hepta.Petal
