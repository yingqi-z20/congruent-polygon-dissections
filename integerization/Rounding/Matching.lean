module

public import Rounding.MatchingStar

@[expose] public section

/-! The integer-valued version of lemma E in `families/整数化.md`.
The integer output is a pointwise reading of the very same local rule.
The real flow and circuit decomposition only enter the proof. -/

noncomputable section
namespace Rounding
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B k : ℕ} {M ε : ℝ}

def binary (F : E → ℝ) (e : E) : ℤ := if F e = 1 then 1 else 0

theorem Bounded.of_int {f : E → ℤ} (hf : ∀ e, |f e| ≤ (B:ℤ)) :
    Bounded B (fun e => (f e:ℝ)) := by
  intro e
  refine ⟨⟨_,rfl⟩,?_⟩
  change |(f e:ℝ)| ≤ (B:ℝ)
  rw [← Int.cast_abs,← Int.cast_natCast]
  exact Int.cast_le.mpr (hf e)

namespace Atlas

def zdiv (A : Atlas G d B) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e ∈ A.star v, f e * ((if G.src e = v then 1 else 0) - (if G.dst e = v then 1 else 0))

theorem Rounded.zdiv_eq {A : Atlas G d B} {f F : E → ℤ}
    (h : A.Rounded (fun e => (f e:ℝ)) (fun e => (F e:ℝ))) :
    A.zdiv F = A.zdiv f := by
  funext v
  apply Int.cast_injective (α := ℝ)
  have h' := h.2 v
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at h'
  simp only [zdiv,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_one]
  exact h'

theorem Rounded.integral {A : Atlas G d B} {f : E → ℤ} {Y : E → ℝ}
    (h : A.Rounded (fun e => (f e:ℝ)) Y) :
    (∀ e, binary Y e = 0 ∨ binary Y e = 1) ∧ A.zdiv (binary Y) = A.zdiv f ∧
      A.Rounded (fun e => (f e:ℝ)) (fun e => (binary Y e:ℝ)) := by
  have he : (fun e => (binary Y e:ℝ)) = Y := by
    funext e
    rcases h.1 e with h'|h' <;> simp [binary,h']
  have hr : A.Rounded (fun e => (f e:ℝ)) (fun e => (binary Y e:ℝ)) := by rwa [he]
  refine ⟨?_,hr.zdiv_eq,hr⟩
  intro e
  unfold binary
  split <;> simp

theorem exists_integral (A : Atlas G d B) (hd : 2 ≤ d) (hε : 0 < ε) {f : E → ℤ}
    {g : E → ℝ} (hf : ∀ e, |f e| ≤ (B:ℤ)) (hg : Interior ε g)
    (hz : G.CircuitSum k M ((fun e => (f e:ℝ))-g)) :
    ∃ F : E → ℤ, (∀ e, F e = 0 ∨ F e = 1) ∧ A.zdiv F = A.zdiv f ∧
      A.Rounded (fun e => (f e:ℝ)) (fun e => (F e:ℝ)) := by
  obtain ⟨Y,hY⟩ := A.exists_rounded hd hε (Bounded.of_int hf) hg hz
  exact ⟨binary Y,hY.integral⟩

def roundInt (A : Atlas G d B) {C : ℕ} (t : Labels V E B C)
    (L : ℕ) (p : ℕ → Size) (f : E → ℤ) : E → ℤ :=
  binary (A.roundFlow t L p (fun e => (f e:ℝ)))

end Atlas

theorem integerization_int (d B k : ℕ) (M ε : ℝ)
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ p : ℕ → Size, B ≤ L ∧
      (∀ i < Cover.J B d, core B L + (p i).w ≤ outer B L) ∧
      ∀ {V E : Type} {G : Graph V E} (A : Atlas G d B) {C : ℕ} (t : Labels V E B C),
        A.Proper t L → ∀ (f : E → ℤ) (g : E → ℝ), (∀ e, |f e| ≤ (B:ℤ)) → Interior ε g →
        G.CircuitSum k M ((fun e => (f e:ℝ))-g) →
          (∀ e, A.roundInt t L p f e = 0 ∨ A.roundInt t L p f e = 1) ∧
          A.zdiv (A.roundInt t L p f) = A.zdiv f := by
  obtain ⟨L,p,hL,hp,h⟩ := integerization d B k M ε hd hB hε
  refine ⟨L,p,hL,hp,?_⟩
  intro V E G A C t ht f g hf hg hz
  have he := (h A t ht _ g (Bounded.of_int hf) hg hz).integral
  exact ⟨he.1,he.2.1⟩

end Rounding
