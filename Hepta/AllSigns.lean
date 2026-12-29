module
public import Hepta.PeriodBlock
public import Hepta.TwinRoot

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Finset Function

def flat : Rate := ⟨fun _ => 0,fun _ _ => (add_zero _).symm⟩

variable {L : Layout 7} {g : Fin 5 → Placement} {m k : ℕ}

theorem wave_triv (d : Rate) (k : ℕ) : trivialSeven (wave d (k*7)) := by
  intro y h
  have he : (y:ℂ)^7 = 1 := by rw [← Circle.coe_pow,h,Circle.coe_one]
  change AddMonoidAlgebra.single (d y) ((y:ℂ)^(k*7)) = _
  rw [d.torsion (by decide) h,mul_comm,pow_mul,he,one_pow]
  exact map_one scalar

theorem singular_mode (hg : L.realizes g) :
    ∃ k, det g (wave flat k) = 0 ∧ (variation L ≠ 0 → (-1:R)^k = -1) := by
  by_cases hv : variation L = 0
  · obtain ⟨f,hf,hn,he⟩ := L.angular_kernel hg
    obtain ⟨k,hk,_⟩ := detect_kernel flat hf hn he
    exact ⟨k,hk,fun h => (h hv).elim⟩
  · obtain ⟨k,hk,he⟩ := detect_kernel flat (finite_variation L) hv (variation_rows hg)
    exact ⟨k,hk,fun _ => (wave_neg flat k).symm.trans (he (odd_variation L))⟩

def balanced (g : Fin 5 → Placement) (k : ℕ) :=
  ∀ d : Rate, ∑ i, signed (wave d k) (g i) = 0

theorem balance_of_mode (hg : L.realizes g)
    (ho : variation L ≠ 0 → (-1:R)^k = -1) (h : ∀ d, det g (wave d (k*7)) = 0) :
    balanced g (k*7) := by
  intro d
  have hp := wave_pulse d (k*7)
  have hd : divides g (wave d (k*7)) := by
    by_cases hn : wave d (k*7) (-1) = -1
    · exact odd_divides hg hp (wave_triv d k) hn
    · let τ := wave d (k*7)
      have hsq : τ (-1)^2 = 1^2 := by rw [← map_pow]; simp
      have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right hn
      apply even_divides hg hp (wave_triv d k) ht
      by_contra hv
      exact hn (by rw [wave_neg,pow_mul,ho hv,Odd.neg_pow (by decide : Odd 7),one_pow])
  rw [signed_sum]
  exact zero_dvd_iff.mp (h d ▸ (show det g (wave d (k*7)) ∣ _ from hd))

theorem balance_or (hg : L.realizes g) (hm : 0 < m) (hp : HasPeriod g m)
    (h3 : ¬3 ∣ m) (h4 : ¬4 ∣ m) : ∃ k, balanced g (k*7) := by
  obtain ⟨k,hk,ho⟩ := singular_mode hg
  exact ⟨k,balance_of_mode hg ho (propagate hg hm hp h3 h4 hk)⟩

def phase (k : ℕ) (a : Placement) : Circle :=
  if a.rev then -((a.u⁻¹)^k) else a.u^k

theorem phase_eval (d : Rate) (k) (a : Placement) :
    evalOne (signed (wave d k) a) = ↑(phase k a) := by
  unfold phase signed
  rw [dagger_of_pulse (wave_pulse d k)]
  split <;> simp

theorem phase_grade (d : Rate) (k) (a : Placement) : d (phase k a) = k * grade d a := by
  unfold phase grade
  split <;> simp

theorem phase_period (hp : HasPeriod g m) (k) (i j) (h : (g i).rev = (g j).rev) :
    phase k (g i) ^ m = phase k (g j) ^ m := by
  unfold phase
  rw [h]
  split
  · rw [← neg_one_mul,← neg_one_mul ((g j).u⁻¹^k),mul_pow,mul_pow,
      pow_right_comm _ k m,pow_right_comm _ k m,inv_pow,inv_pow,hp i j h]
    simp [inv_pow]
  · rw [pow_right_comm,pow_right_comm (g j).u,hp i j h]

theorem phase_sum (h : balanced g k) : ∑ i, (phase k (g i):ℂ) = 0 := by
  simpa only [map_sum,phase_eval,map_zero] using congrArg evalOne (h flat)


theorem twin_fin (hs : balanced g k) {i j : Fin 5} (hn : i ≠ j)
    (hr : (g i).rev = (g j).rev) (hu : (g i).u^k = (g j).u^k) (v : Fin 5)
    (hm : 0 < m) (hp : HasPeriod g m) :
    IsOfFinOrder ((phase k (g v):ℂ) / (phase k (g i):ℂ)) := by
  have hf : IsOfFinOrder (phase k (g v) / phase k (g i)) := by
    rw [Rate.finite_iff]
    intro d
    have e : wave d k (g i).u = wave d k (g j).u := by
      change AddMonoidAlgebra.single (d (g i).u) (((g i).u:ℂ)^k) =
        AddMonoidAlgebra.single (d (g j).u) (((g j).u:ℂ)^k)
      rw [hp.grades hm d i j hr,← Circle.coe_pow,← Circle.coe_pow,hu]
    have he : signed (wave d k) (g i) = signed (wave d k) (g j) := by
      rw [signed,signed,hr,e]
    have hg := no_twin (by decide) (fun v => signed_pulse (wave_pulse d k) (g v))
      (fun v => signed_at d k (g v)) (hs d) hn he v
    rw [d.div,phase_grade,phase_grade,hg,sub_self]
  obtain ⟨n,hp,he⟩ := hf.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,by rw [← Circle.coe_div,← Circle.coe_pow,he,Circle.coe_one]⟩

end Hepta.Gr
