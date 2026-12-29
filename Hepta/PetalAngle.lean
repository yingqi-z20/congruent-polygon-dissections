module
public import Hepta.PetalLimit

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

def folded (a : ℕ) :=
  if a % 42 ≤ 21 then a % 42 else 42 - a % 42

theorem reflect_axis {ρ : ℂ} (h : Compass ρ) : Compass (conj ρ) := by
  have he := inv_eq_conj h.norm
  refine ⟨by rw [← he]; exact h.prim.inv,?_⟩
  rw [conj_re]; exact h.range

theorem power_pair {ρ : ℂ} (h : Compass ρ) (u : ℕ) :
    ρ^u = ρ^(folded u) ∨ ρ^u = conj (ρ^(folded u)) := by
  rw [folded,← pow_mod_eq h.prim.pow_eq_one u]
  split
  · left; rfl
  · right; exact h.reverse _ _ (by omega)

theorem gap {ρ : ℂ} (h : Compass ρ) {d : ℕ} (hd : d=7 ∨ d=14) :
    1 ≤ ‖ρ^d-conj (ρ^d)‖ := by
  rcases hd with rfl|rfl
  · rw [← Axis.forward h]; exact Axis.norm h
  · rw [← h.reverse 28 14 rfl,Axis.opposed h]; exact Axis.norm h

def Arrangement (L : Layout 7) (n : ℕ) (η u : ℂ) : Prop :=
  ∃ F : Fan L n, F.η=η ∧ ∀ z, F.g z = F.g 0 + u*z

theorem rule_out {ρ : ℂ} {L : Layout 7} {n d a i : ℕ} (h : Compass ρ)
    (hd : d=7 ∨ d=14) (ha : folded a=d)
    (hb : Block ⟨n,d,folded i⟩) (hr : Arrangement L n (ρ^a) (ρ^i)) : False := by
  obtain ⟨F,he,hg⟩ := hr
  have hx : F.η=ρ^d ∨ conj F.η=ρ^d := by
    rw [he,← ha]
    rcases power_pair h a with hh|hh
    · left; exact hh
    · right; rw [hh,conj_conj]
  rcases power_pair h i with hi|hi
  · rw [hi] at hg
    exact Fan.orient (s:=⟨n,d,folded i⟩) h F (gap h hd) hx hg hb
  · rw [hi,map_pow] at hg
    have he' : F.η=(conj ρ)^d ∨ conj F.η=(conj ρ)^d := by
      rw [← map_pow]
      rcases hx with h₁|h₁
      · exact .inr (congrArg conj h₁)
      · left; rw [← h₁,conj_conj]
    exact Fan.orient (s:=⟨n,d,folded i⟩) (reflect_axis h) F (gap (reflect_axis h) hd) he' hg hb

end Hepta.Petal
