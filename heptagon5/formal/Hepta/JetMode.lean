module
public import Hepta.LiftEquations
public import Hepta.Fourier
public import Hepta.Mirror

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Function Finset Matrix Module Complex
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

def xy (x : Cycle m) : ℂ := x.val

omit [NeZero m] in
theorem xy_pow (x : Cycle m) : xy x ^ m = 1 := by
  rw [xy,← Circle.coe_pow,Cycle.powers,Circle.coe_one]

omit [NeZero m] in
theorem xy_ne (x : Cycle m) : xy x ≠ 0 := Circle.coe_ne_zero _

omit [NeZero m] in
theorem xy_conj (x : Cycle m) : conj (xy x) = (xy x)⁻¹ :=
  (inv_eq_conj (Circle.norm_coe _)).symm

abbrev Duo := Bool → ℂ
abbrev Profile (m : ℕ) := Deck m → ℂ

def pick (j : ℕ) : Profile m →ₗ[ℂ] Duo where
  toFun f b := ∑ x : Cycle m, (xy x)⁻¹ ^ j * f (b,x)
  map_add' f g := by ext1; simp [mul_add,sum_add_distrib]
  map_smul' c f := by ext1; simp [mul_sum,mul_left_comm]

theorem pick_apply (u : Profile m) (j b) : pick j u b =
    ∑ x : Cycle m, (xy x)⁻¹ ^ j * u (b,x) := rfl

theorem pick_period (u : Profile m) (j) : pick (j+m) u = pick j u := by
  funext b
  simp only [pick_apply,pow_add,inv_pow,xy_pow,inv_one,mul_one]

theorem pick_separate (u : Profile m) (h : ∀ j : Fin m, pick j.val u = 0) : u = 0 := by
  have he (b : Bool) : (fun x : Cycle m => u (b,x⁻¹)) = 0 := by
    apply Cycle.separate
    intro j
    change (∑ x : Cycle m, u (b,x⁻¹) * xy x ^ j.val) = _
    rw [← Equiv.sum_comp (Equiv.inv (Cycle m))]
    have ht := congrFun (h j) b
    simpa [pick_apply,xy,mul_comm] using ht
  funext ⟨b,x⟩
  simpa using congrFun (he b) x⁻¹

/-- Observe each exponent together with its conjugate. -/
def both : ℂ →+ ℂ := AddMonoidHom.id ℂ + (starRingEnd ℂ).toAddMonoidHom

theorem both_apply (z) : both z = z + conj z := rfl

end Hepta.Jet
namespace Hepta.Diagram
open Jet Function Finset Matrix Complex
open scoped ComplexConjugate
variable {m : ℕ} {g : Fin 5 → Placement} (D : Diagram g m)

def freq (b : Bool) (i : Fin 5) : Cycle m := if b then (D.coeff i)⁻¹ else D.coeff i

def trans (b : Bool) (i : Fin 5) : ℂ := (g i).vec (D.row (b,1))

def term (j p q : ℕ) (u : Duo) : Duo := fun b =>
  ∑ i, (xy (D.freq b i))^j * D.trans b i ^ p * conj (D.trans b i)^q * u (b ^^ (g i).rev)

theorem step_form (i) (b : Bool) (x : Cycle m) :
    D.perm i (b,x) = (b ^^ (g i).rev,x*D.freq b i) := by
  cases b <;> cases hr : (g i).rev <;> simp [perm,freq,hr,Equiv.prodShear]

theorem shift_form (i) (b : Bool) (x : Cycle m) :
    D.valAt both i (b,x) = xy x * D.trans b i + (xy x)⁻¹ * conj (D.trans b i) := by
  have he : (g i).vec (D.row (b,x)) = xy x * D.trans b i := by
    cases b <;> simp [Placement.vec,vect,trans,row,xy,mul_assoc]
  rw [valAt,he,both_apply,map_mul,xy_conj]

variable [NeZero m]

theorem pick_shift (j) (u : Profile m) (b : Bool) (i) :
    (∑ x : Cycle m, (xy x)⁻¹ ^ j * u (D.perm i (b,x))) =
      xy (D.freq b i) ^ j * pick j u (b ^^ (g i).rev) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (D.freq b i)⁻¹),pick_apply,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_mulRight,step_form,xy,Subgroup.coe_mul,
    Subgroup.coe_inv,Circle.coe_mul,Circle.coe_inv,_root_.mul_inv_rev,inv_inv,mul_pow,mul_assoc,
    inv_mul_cancel,mul_one]

theorem pick_term (j p q) (u : Profile m) (b) :
    D.term j p q (pick j u) b =
    ∑ i, ∑ x : Cycle m, D.trans b i ^ p * conj (D.trans b i) ^ q *
      ((xy x)⁻¹ ^ j * u (D.perm i (b,x))) := by
  unfold term
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,pick_shift]
  ring

theorem pick_angular (j) (u : Profile m) :
    pick j (D.angular ℂ *ᵥ u) = D.term j 0 0 (pick j u) := by
  funext b
  rw [pick_apply,pick_term]
  simp only [angular_apply,pow_zero,mul_one,one_mul,mul_sum]
  rw [sum_comm]

theorem pick_derivative (j) (u : Profile m) :
    pick (j+1) (D.derivative both u) =
      D.term j 1 0 (pick j u) + D.term (j+2) 0 1 (pick (j+2) u) := by
  funext b
  rw [pick_apply,Pi.add_apply,pick_term,pick_term,← sum_add_distrib]
  simp only [derivative,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [shift_form]
  simp only [pow_succ]
  have hn := xy_ne x
  field_simp

theorem pick_quad (j) (u : Profile m) :
    pick (j+2) (D.quad both u) =
      (2:ℂ)⁻¹ • D.term j 2 0 (pick j u) + D.term (j+2) 1 1 (pick (j+2) u)
       + (2:ℂ)⁻¹ • D.term (j+4) 0 2 (pick (j+4) u) := by
  funext b
  simp only [pick_apply,quad,mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp only [pick_term,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [shift_form]
  simp only [pow_succ]
  have hn := xy_ne x
  field_simp
  ring




/-- The first three coefficients of a lifted vector in the Fourier basis.
Indices are natural numbers and the three functions are periodic of period m. -/
structure Strand (u w y : ℕ → Duo) : Prop where
  periodic : ∀ j, u (j+m) = u j
  periodicW : ∀ j, w (j+m) = w j
  periodicY : ∀ j, y (j+m) = y j
  zero : ∀ j, D.term j 0 0 (u j) = 0
  one : ∀ j, D.term (j+1) 0 0 (w (j+1)) + (D.term j 1 0 (u j) +
    D.term (j+2) 0 1 (u (j+2))) = 0
  two : ∀ j, D.term (j+2) 0 0 (y (j+2)) + (D.term (j+1) 1 0 (w (j+1)) +
     D.term (j+3) 0 1 (w (j+3))) + ((2:ℂ)⁻¹ • D.term j 2 0 (u j) +
    D.term (j+2) 1 1 (u (j+2)) + (2:ℂ)⁻¹ • D.term (j+4) 0 2 (u (j+4))) = 0

theorem strand_exists {f : Profile m} (h : f ∈ D.stable both) :
    ∃ w y, D.Strand (fun j => pick j f) w y := by
  obtain ⟨v,r,h₁,h₂⟩ := D.two_coeff both h
  have h₀ := D.stable_rows both h
  refine ⟨fun j => pick j v,fun j => pick j r,pick_period f,pick_period v,pick_period r,?_,?_,?_⟩
  · intro j
    rw [← pick_angular,h₀,map_zero]
  · intro j
    have e := congrArg (pick (j+1)) h₁
    rw [map_add,pick_angular,pick_derivative,map_zero] at e
    exact e
  · intro j
    have e := congrArg (pick (j+2)) h₂
    rw [map_add,map_add,pick_angular,pick_derivative (j:=j+1),pick_quad,map_zero] at e
    exact e

theorem need_coordinates {L : Layout 7} (hg : L.realizes g) (h₇ : 7 ∣ m)
    {ι : Type} [Fintype ι] (j : ι → ℕ) (c : ι → Bool)
    (h : ∀ u w y, D.Strand u w y → (∀ i, u (j i) (c i) = 0) → ∀ k : Fin m, u k.val = 0) :
    4 * groups m ≤ Fintype.card ι := by
  let S := D.stable both
  let b (i : ι) := (LinearMap.proj (c i) : Duo →ₗ[ℂ] ℂ).comp
    ((pick (m:=m) (j i)).comp S.subtype)
  let B := LinearMap.pi b
  have hi : Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨w,y,hh⟩ := D.strand_exists x.property
    exact Subtype.ext (pick_separate x.val (h _ _ _ hh (fun i => congrFun hx i)))
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at hh
  exact (D.stable_bound both hg h₇).trans hh

end Hepta.Diagram

