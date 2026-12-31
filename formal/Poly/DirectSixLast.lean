module

public import Poly.DirectSixPartner
public import Poly.DirectSixResidue

@[expose] public section

/-! Exact exclusion of the final vector of section 6. There is no
assumption about the other rows of the external rank enumeration. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Set Complex

variable {n k m p : ℕ} {η : ℂ} {ρ : ZMod p} {τ : Fin k → ℂ}

theorem rho30 : IsPrimitiveRoot (4 : ZMod 61) 30 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro l hl hlt
  exact (by decide : ∀ i : Fin 30, i ≠ 0 → (4 : ZMod 61)^i.val ≠ 1)
    ⟨l,hlt⟩ (by simp [hl.ne'])

theorem rho60 : IsPrimitiveRoot (2 : ZMod 61) 60 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro l hl hlt
  exact (by decide : ∀ i : Fin 60, i ≠ 0 → (2 : ZMod 61)^i.val ≠ 1)
    ⟨l,hlt⟩ (by simp [hl.ne'])

theorem root367 : IsPrimitiveRoot (47 : ZMod 367) 61 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro l hl hlt
  exact (by decide : ∀ i : Fin 61, i ≠ 0 → (47 : ZMod 367)^i.val ≠ 1)
    ⟨l,hlt⟩ (by simp [hl.ne'])

theorem reduce_power {R : Type*} [Monoid R] {x : R} (hx : x^m = 1) (j : ℕ) :
    x^j = x^(j%m) := by
  calc
    x^j = x^(m*(j/m)+j%m) := by rw [Nat.div_add_mod]
    _ = x^(j%m) := by rw [pow_add,pow_mul,hx,one_pow,one_mul]

theorem Compatible.equal {f : lattice η τ →+ ZMod p}
    (hf : Compatible η τ ρ f) {a b : ℕ} {i j : Fin k}
    (he : η^a*(k*τ i - ∑ l, τ l) = η^b*(k*τ j - ∑ l, τ l)) :
    let w := fun l => f (entry η τ l)
    ρ^a*(k*w i - ∑ l, w l) = ρ^b*(k*w j - ∑ l, w l) := by
  let V (i : Fin k) := k • entry η τ i - ∑ l, entry η τ l
  have hw (i : Fin k) : f (V i) = k*f (entry η τ i) - ∑ l, f (entry η τ l) := by
    unfold V
    rw [map_sub,map_nsmul,nsmul_eq_mul,map_sum]
  have hs (d : ℕ) (i : Fin k) :
      ((gen η ^ d • V i : lattice η τ):ℂ) = η^d * (k*τ i - ∑ l, τ l) := by
    change ((gen η ^ d : coeff η):ℂ) * (V i:ℂ) = _
    unfold V
    rw [Subalgebra.coe_pow,gen_coe,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      nsmul_eq_mul]
    rfl
  have he' : gen η ^ a • V i = gen η ^ b • V j := Subtype.ext (by rw [hs,hs,he])
  have H := congrArg f he'
  rw [hf.power,hf.power,hw,hw] at H
  exact H

def exponents : Fin 6 → ℕ := ![6,12,18,24,5,25]

def survivor : Fin 6 → ZMod 61 := ![1,10,30,27,0,0]

theorem sum_exceptional (hη : IsPrimitiveRoot η 30) :
    ∑ i, η^(exponents i) = 0 := by
  have h₅ : IsPrimitiveRoot (η^6) 5 := hη.pow (by decide) (by decide)
  have h := h₅.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ,← pow_mul] at h
  have h₁₅ : η^15 = -1 := by
    have hs : (η^15)^2 = 1 := by rw [← pow_mul]; exact hη.pow_eq_one
    exact (sq_eq_one_iff.mp hs).resolve_left (hη.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have h₁₀ : η^10 ≠ 1 := hη.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have h₆ : η^5 + η^25 = 1 := by
    have hne : η^5 + 1 ≠ 0 := fun e => h₁₀ (by
      rw [show 10 = 5*2 by decide,pow_mul,eq_neg_of_add_eq_zero_left e]; norm_num)
    apply mul_left_cancel₀ hne
    linear_combination hη.pow_eq_one + η^10*h₁₅
  simp [Fin.sum_univ_succ,exponents]
  linear_combination h + h₆

/-- An order-m direct dissection yields a residual vector with a
normalized first nonzero entry over the prime field. -/
theorem specialize [Fact p.Prime] [NeZero (m : ZMod p)]
    (D : Dissection n k) (hn : 3 ≤ n) (hdiv : ¬ k ∣ 2*n) (hm : 0 < m)
    (hη : IsPrimitiveRoot η m) (hρ : IsPrimitiveRoot ρ m)
    (b : Fin k → ℕ) (t : Fin k → ℂ) (hf : ∀ i z, D.f i z = η^(b i)*z + t i)
    (i j : Fin k) (hij : η^(b i) ≠ η^(b j)) :
    ∃ a c : ℂ, let τ := residual (fun l => η^(b l)) t a c
               τ i = 0 ∧ τ j = 0 ∧
               ∃ f : lattice η τ →+ ZMod p, Compatible η τ ρ f ∧
                 Normalized (fun l => f (entry η τ l)) := by
  obtain ⟨a,c,ha,hc⟩ := normalize (u:=fun l => η^(b l)) (i:=i) (j:=j) hij t
  refine ⟨a,c,ha,hc,?_⟩
  exact residue hm hη hρ _ (residual_nonzero D hn hdiv hf a c)

private theorem finite_conflict (i j : Fin 6) (hij : i ≠ j)
    (he : exponents i * 5 % 30 = exponents j * 5 % 30) :
    4^(exponents j)*(6*survivor i - ∑ l, survivor l) ≠
      4^(exponents i)*(6*survivor j - ∑ l, survivor l) := by
  have hs : ∑ i, survivor i = 7 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    decide
  rw [hs]
  exact (by decide : ∀ i j : Fin 6, i ≠ j →
    exponents i * 5 % 30 = exponents j * 5 % 30 →
    4^(exponents j)*(6*survivor i - 7) ≠
      4^(exponents i)*(6*survivor j - 7)) i j hij he

/-- No actual five-gon dissection in the exceptional order-30 model
can reduce to (1,10,30,27,0,0), for any compatible reduction. -/
theorem no_survivor (D : Dissection 5 6) (hη : IsPrimitiveRoot η 30)
    (t : Fin 6 → ℂ) (hf : ∀ i z, D.f i z = η^(exponents i)*z + t i)
    (a c : ℂ) :
    let τ := residual (fun i => η^(exponents i)) t a c
    ∀ f : lattice η τ →+ ZMod 61, Compatible η τ 4 f →
      (fun i => f (entry η τ i)) ≠ survivor := by
  intro τ f hc h
  obtain ⟨i,j,hij,_,hp,he⟩ := partner_relation D (by decide) (by decide) hf
    (sum_exceptional hη) a c
  rw [← pow_mul,← pow_mul,reduce_power hη.pow_eq_one,reduce_power hη.pow_eq_one
    (exponents j * 5)] at hp
  have hd := hη.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hp
  apply finite_conflict i j hij hd
  rw [← h]
  exact hc.equal he

end Poly.DirectSix
