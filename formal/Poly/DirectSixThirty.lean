module

public import Poly.DirectSixScan
public import Poly.DirectSixCases

@[expose] public section

/-!
# The order-thirty obstruction

Two pentagon partners force one of six homogeneous linear equations on
the four residual coordinates. In every such plane at least five of the
eight missing modes return, in addition to the twenty-two constant ones.
-/

noncomputable section
namespace Poly.DirectSix.Series
local notation "K" => ZMod 61

namespace Gaps

def weight (i j k : Fin 6) : K :=
  4^(exponents j) * ((if i = k then 6 else 0)-1) -
  4^(exponents i) * ((if j = k then 6 else 0)-1)

theorem expand (i j : Fin 6) (w : Fin 6 → K) :
    (∑ k, weight i j k * w k) =
      4^(exponents j) * (6*w i - ∑ l, w l) - 4^(exponents i) * (6*w j - ∑ l, w l) := by
  simp [weight,sub_mul,mul_assoc,ite_mul,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem coefficients (i j : Fin 6) (hij : i ≠ j)
    (he : exponents i * 5 % 30 = exponents j * 5 % 30) :
    ∃ l : Fin 6, weight i j 3 ≠ 0 ∧
      weight i j 0 = -(a l:K) * weight i j 3 ∧
      weight i j 1 = -(b l:K) * weight i j 3 ∧
      weight i j 2 = -(c l:K) * weight i j 3 := by
  revert i j
  decide +kernel

theorem on_plane {w : Fin 6 → K} (h4 : w 4 = 0) (h5 : w 5 = 0)
    (i j : Fin 6) (hij : i ≠ j) (hp : exponents i * 5 % 30 = exponents j * 5 % 30)
    (h : 4^(exponents j)*(6*w i - ∑ l, w l) = 4^(exponents i)*(6*w j - ∑ l, w l)) :
    ∃ l : Fin 6, w 3 = a l * w 0 + b l * w 1 + c l * w 2 := by
  obtain ⟨l,hu,h₀,h₁,h₂⟩ := coefficients i j hij hp
  have h' := (expand i j w).trans (sub_eq_zero.mpr h)
  rw [Fin.sum_univ_six,h₀,h₁,h₂,h4,h5] at h'
  refine ⟨l,mul_left_cancel₀ hu ?_⟩
  linear_combination h'

theorem projected {w : Fin 6 → K} (h4 : w 4 = 0) (h5 : w 5 = 0)
    (l : Fin 6) (ht : w 3 = a l * w 0 + b l * w 1 + c l * w 2) :
    w = vec (w 0).val (w 1).val (w 2).val
      (fourth l (w 0).val (w 1).val (w 2).val) := by
  ext i
  fin_cases i <;> simp [vec,h4,h5,ht,fourth,ZMod.natCast_mod]

theorem gain_count {w : Fin 6 → K} (hw : Normalized w) (h4 : w 4 = 0) (h5 : w 5 = 0)
    (l : Fin 6) (ht : w 3 = a l * w 0 + b l * w 1 + c l * w 2) :
    5 ≤ (Finset.univ.filter fun j => gain w j ≠ 0).card := by
  obtain ⟨i,hi,hz⟩ := hw
  obtain ⟨ht₁,ht₂,ht₃⟩ := planes l
  rw [projected h4 h5 l ht]
  apply passed
  have h1 : (1:K).val = 1 := by decide
  fin_cases i
  · change w 0 = 1 at hi
    rw [hi,h1]
    exact ht₁ ⟨_,ZMod.val_lt (w 1)⟩ ⟨_,ZMod.val_lt (w 2)⟩
  · change w 1 = 1 at hi
    rw [hz 0 (by decide),hi,h1,ZMod.val_zero]
    exact ht₂ ⟨_,ZMod.val_lt (w 2)⟩
  · change w 2 = 1 at hi
    rw [hz 0 (by decide),hz 1 (by decide),hi,h1,ZMod.val_zero]
    exact ht₃
  · have h3 : w 3 = 0 := by
      rw [ht,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)]
      simp
    exact (zero_ne_one (h3.symm.trans hi)).elim
  · exact (zero_ne_one (h4.symm.trans hi)).elim
  · exact (zero_ne_one (h5.symm.trans hi)).elim

end Gaps

theorem thirty : Case30 := by
  let : NeZero ((30:ℕ):K) := ⟨by decide⟩
  intro D η t hη hf hr
  have hne : η^exponents 4 ≠ η^exponents 5 := fun h =>
    (by decide : exponents 4 ≠ exponents 5) (hη.pow_inj (by decide) (by decide) h)
  obtain ⟨a,c,h4,h5,f,hc,hw⟩ := DirectSix.specialize D (by decide) (by decide)
    (by decide) hη rho30 exponents t hf 4 5 hne
  obtain ⟨i,j,hij,_,hp,he⟩ := partner_relation D (by decide) (by decide) hf
    (sum_exceptional hη) a c
  rw [← pow_mul,← pow_mul,reduce_power hη.pow_eq_one,reduce_power hη.pow_eq_one
    (exponents j * 5)] at hp
  have hd := hη.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hp
  obtain ⟨l,hl⟩ := Gaps.on_plane (entry_zero f h4) (entry_zero f h5) i j hij hd (hc.equal he)
  have hg := Gaps.gain_count hw (entry_zero f h4) (entry_zero f h5) l hl
  rw [← residual_rank hη.pow_eq_one exponents t a c] at hr
  obtain ⟨v,hv,hR⟩ := specialize (by decide) hη exponents f
  let w := fun i => f (entry η _ i)
  have hv' (r : Fin 30) (i) : ExpTo (linear 4 w r i) (v r i) := by
    have h := hv r i
    rw [hc.power] at h
    exact h
  have hu := (Gaps.bound hv').trans (hR.trans hr)
  exact (by decide : ¬ 22 + 5 ≤ 26) ((Nat.add_le_add_left hg 22).trans hu)

end Poly.DirectSix.Series
