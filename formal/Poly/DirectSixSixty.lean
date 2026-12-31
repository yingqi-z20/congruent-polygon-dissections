module

public import Poly.DirectSixTest
public import Poly.DirectSixCases

@[expose] public section

/-!
# The sixty-angle branch

The fifteenth power already excludes six patterns. For the others,
an additive coordinate in each of the two reciprocal eigenspaces
yields a system of eight bilinear equations, with two nonzero inputs.
-/

noncomputable section
namespace Poly.DirectSix.Series
open Matrix
local notation "K" => ZMod 181

theorem primitive181 : IsPrimitiveRoot (6:K) 60 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) ?_
  intro l hl hu
  exact (by decide +kernel : ∀ i : Fin 60, i ≠ 0 → (6:K)^i.val ≠ 1)
    ⟨l,hu⟩ (by simp [hl.ne'])

theorem get_pattern (b : Fin 6 → ℕ)
    (hb : ∀ i, b i < 60) (he : ∀ i, b i % 30 = exponents i) (h5 : b 5 = 25) :
    ∃ a : Fin 32, b = pattern a := by
  let a := b 0 / 30 + 2 * (b 1 / 30) + 4 * (b 2 / 30) +
           8 * (b 3 / 30) + 16 * (b 4 / 30)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  refine ⟨⟨a,by dsimp [a]; omega⟩,funext fun i => ?_⟩
  rw [pattern,← he,Nat.shiftRight_eq_div_pow]
  fin_cases i <;> norm_num [a] <;> omega

private def re4 (s : ℕ) : ℤ := ![1,0,-1,0] ⟨s%4, Nat.mod_lt _ (by decide)⟩
private def im4 (s : ℕ) : ℤ := ![0,1,0,-1] ⟨s%4, Nat.mod_lt _ (by decide)⟩

private theorem fourth_pow {q : ℂ} (hq : q^2 = -1) (n : ℕ) :
    q^n = (re4 n : ℂ) + q*(im4 n:ℂ) := by
  have he : q^4 = 1 := by rw [show 4 = 2*2 by rfl,pow_mul,hq]; norm_num
  rw [reduce_power he n,re4,im4]
  suffices ∀ t : Fin 4, q^t.val =
      ((![1,0,-1,0] t : ℤ):ℂ) + q*((![0,1,0,-1] t : ℤ):ℂ) from
    this ⟨n%4, Nat.mod_lt _ (by decide)⟩
  intro t
  fin_cases t <;> norm_num [hq,pow_succ q 2]

theorem ok_pattern {η : ℂ} (hη : IsPrimitiveRoot η 60) (a : Fin 32)
    (h15 : (∑ i, (η ^ pattern a i) ^ 15) ≠ 0) : allowed a := by
  by_contra h
  have hs : (∑ i, re4 (pattern a i)) = 0 ∧ (∑ i, im4 (pattern a i)) = 0 :=
    (by decide +kernel : ∀ c : Fin 32, ¬ allowed c →
      (∑ i, re4 (pattern c i)) = 0 ∧ (∑ i, im4 (pattern c i)) = 0) a h
  have ht : η^30 = -1 :=
    (sq_eq_one_iff.mp (show (η^30)^2 = 1 by rw [← pow_mul]; exact hη.pow_eq_one)).resolve_left
      (hη.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hy (i) : (η ^ pattern a i) ^ 15 =
      (re4 (pattern a i):ℂ) + η^15*(im4 (pattern a i):ℂ) := by
    rw [← pow_mul,mul_comm,pow_mul,fourth_pow (q:=η^15) (by rw [← pow_mul]; exact ht)]
  apply h15
  simp_rw [hy,Finset.sum_add_distrib,← Finset.mul_sum,← Int.cast_sum,hs.1,hs.2]
  simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem spectrum (a : Fin 32) (ha : allowed a) :
    52 ≤ (Finset.univ.filter fun t : Fin 60 => phase (6:K) (pattern a) t ≠ 0).card ∧
    ∀ j, let s := (tone j).val
         2 ≤ s ∧ phase (6:K) (pattern a) s = 0 ∧
         phase (6:K) (pattern a) (s+1) ≠ 0 ∧ phase (6:K) (pattern a) (s-1) ≠ 0 ∧
         phase (6:K) (pattern a) (s+2) ≠ 0 ∧ phase (6:K) (pattern a) (s-2) ≠ 0 := by
  revert a
  decide +kernel

theorem normalized_nonzero {p k : ℕ} [Fact p.Prime] {x : Fin k → ZMod p}
    (hx : Normalized x) (hz : ∀ i, x i = 0) : False := by
  obtain ⟨i,hi,_⟩ := hx
  exact zero_ne_one ((hz i).symm.trans hi)

theorem bilinear_system {η : ℂ} (hη : IsPrimitiveRoot η 60) {a : Fin 32}
    (ha : allowed a) {τ : Fin 6 → ℂ} (hR : directRank 60 η (pattern a) τ ≤ 52)
    {f g : lattice η τ →+ K} (hf : Compatible η τ 6 f) (hg : Compatible η τ 6⁻¹ g) :
    ∀ j, mix 6 (pattern a) (fun i => f (entry η τ i)) (fun i => g (entry η τ i))
      (tone j) = 0 := by
  obtain ⟨v,hv,hr⟩ := specialize (by decide) hη (pattern a) (f+g)
  let x := fun i => f (entry η τ i)
  let y := fun i => g (entry η τ i)
  have hv' (j : Fin 60) (i) : ExpTo (pert 6 x y j i) (v j i) := by
    have h := hv j i
    rw [AddMonoidHom.add_apply,hf.power,hg.power] at h
    exact h
  obtain ⟨hc,hc'⟩ := spectrum a ha
  intro j
  obtain ⟨hl,hs,hp,hm,hp',hm'⟩ := hc' j
  apply no_extra_mode primitive181 (fun s : Fin 60 => phase (6:K) (pattern a) s)
    (phase_reaches primitive181.pow_eq_one hv' (pattern a)) (tone j) _ hs
    (hr.trans (hR.trans hc))
  exact mix_reaches primitive181.pow_eq_one (primitive181.ne_zero (by decide)) (by decide)
    hv' _ _ hl (by decide) hs hp hm hp' hm'

/-- The only finite certificate used here is the absence of a nontrivial
common zero of eight explicit bilinear forms. -/
theorem sixty (hcert : NoPair) : Case60 := by
  let : NeZero ((60:ℕ):K) := ⟨by decide +kernel⟩
  intro D η b t hη hb he h5 hf h15 hr
  have hij : η^(b 4) ≠ η^(b 5) := by
    intro h
    have hh := hη.pow_inj (hb 4) (hb 5) h
    have h4 := he 4
    rw [hh,h5] at h4
    exact (by decide : 25%30 ≠ exponents 4) h4
  obtain ⟨z,c,h4,h5',f,hf',hx⟩ := DirectSix.specialize D (by decide) (by decide)
    (by decide) hη primitive181 b t hf 4 5 hij
  obtain ⟨a,rfl⟩ := get_pattern b hb he h5
  have ha := ok_pattern hη a h15
  obtain ⟨g,hg,hy⟩ := residue (by decide) hη primitive181.inv _
    (residual_nonzero D (by decide) (by decide) hf z c)
  rw [← residual_rank hη.pow_eq_one (pattern a) t z c] at hr
  exact (hcert a ha _ _ (entry_zero f h4) (entry_zero f h5') (entry_zero g h4)
    (entry_zero g h5') (bilinear_system hη ha hr hf' hg)).elim
      (normalized_nonzero hx) (normalized_nonzero hy)

end Poly.DirectSix.Series
