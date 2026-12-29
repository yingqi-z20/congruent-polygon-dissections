module
public import Hepta.OffCharge

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal Finset Filter


variable {p : ℂ → ℤ} {z a b : ℂ} {K : Set ℂ}

theorem Strip.one_side (hp : Strip p) (hz : p z≠0) (hn : a.re ≠ b.re)
    (hc : Convex ℝ K) (hv : ∀ x, p (x+a) ≠ p (x+b) → x∈K) :
    z-a∈K := by
  obtain ⟨n,hn'⟩ := hp.jump hz (show (b-a).re≠0 by rw [sub_re]; exact sub_ne_zero.mpr hn.symm)
  obtain ⟨m,hm⟩ := hp.jump hz (show (a-b).re≠0 by rw [sub_re]; exact sub_ne_zero.mpr hn)
  have h₁ : z-a+(n:ℂ)*(b-a)∈K := by
    apply hv
    rw [show z-a+(n:ℂ)*(b-a)+a=z+(n:ℂ)*(b-a) by ring,
      show z-a+(n:ℂ)*(b-a)+b=z+(n:ℂ)*(b-a)+(b-a) by ring]
    exact hn'
  have h₂ : z-b+(m:ℂ)*(a-b)∈K := by
    apply hv
    rw [show z-b+(m:ℂ)*(a-b)+b=z+(m:ℂ)*(a-b) by ring,
      show z-b+(m:ℂ)*(a-b)+a=z+(m:ℂ)*(a-b)+(a-b) by ring]
    exact hm.symm
  have ht : ((m:ℝ)+1+n) ≠ 0 := by positivity
  have hh := hc h₁ h₂ (a:=(m+1)/((m:ℝ)+1+n)) (b:=n/((m:ℝ)+1+n))
    (by positivity) (by positivity) (by field_simp)
  rw [real_smul,real_smul] at hh
  convert hh using 1
  push_cast
  have h : (m:ℂ)+1+n ≠ 0 := by exact_mod_cast ht
  field_simp
  ring

theorem Strip.both (hp : Strip p) (hz : p z≠0) (hn : a.re ≠ b.re)
    (hc : Convex ℝ K) (hv : ∀ x, p (x+a) ≠ p (x+b) → x∈K) :
    z-a∈K ∧ z-b∈K :=
  ⟨hp.one_side hz hn hc hv,hp.one_side hz hn.symm hc fun x h => hv x h.symm⟩

def Paired (K : Set ℂ) (t : ℂ) := {x | x∈K ∧ t-x∈K}

theorem Paired.convex (t : ℂ) (hc : Convex ℝ K) : Convex ℝ (Paired K t) := by
  intro x hx y hy u v hu hv hh
  refine ⟨hc hx.1 hy.1 hu hv hh,?_⟩
  have h := hc hx.2 hy.2 hu hv hh
  rwa [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hh,one_smul] at h

theorem Strip.together (hp : Strip p) (hz : p z≠0) (hn : a.re ≠ b.re) {c : ℂ}
    (ht : a+b+c=0) (hc : Convex ℝ K) (hv : ∀ x, p (x+a) ≠ p (x+b) → x∈Paired K c) :
    (z-a∈K ∧ -z-a∈K) ∧ (z-b∈K ∧ -z-b∈K) := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := hp.both hz hn (Paired.convex c hc) hv
  rw [show c-(z-a) = -z-b by linear_combination ht] at ha'
  rw [show c-(z-b) = -z-a by linear_combination ht] at hb'
  exact ⟨⟨ha,hb'⟩,⟨hb,ha'⟩⟩

end Hepta.Offset
