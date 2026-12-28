module
public import Hepta.SeriesRank

@[expose] public section
noncomputable section
namespace Hepta.Jet
open PowerSeries Matrix Function AddMonoidAlgebra Finset

def expo (a : ℂ →+ ℂ) : Multiplicative ℂ →* Ser where
  toFun x := rescale (a x.toAdd) (exp ℂ)
  map_one' := by simp [rescale_zero]
  map_mul' x y := by simp [exp_mul_exp_eq_exp_add]

def eval (a : ℂ →+ ℂ) := liftNCRingHom (Int.castRingHom Ser) (expo a) fun _ _ => Commute.all ..

@[simp] theorem eval_X (a : ℂ →+ ℂ) (x) : eval a (Hepta.X x) = rescale (a x) (exp ℂ) := by
  simp [eval,Hepta.X,liftNCRingHom_single,expo]

theorem origin (a : ℂ →+ ℂ) : constantCoeff.comp (eval a) = collapse ℂ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro n
    simp [eval,liftNCRingHom_single,expo,collapse,weight,rescale_zero]
  · intro t
    change constantCoeff (eval a (Hepta.X t)) = collapse ℂ (Hepta.X t)
    rw [eval_X,collapse_X,← coeff_zero_eq_constantCoeff_apply,coeff_rescale]
    simp

/-- The trial column has constant term u and linear term v. -/
def trial (u v : ℂ) : Ser := C u + C v * PowerSeries.X

theorem expand (x u v : ℂ) :
    rescale x (exp ℂ) * trial u v =
    rescale x (exp ℂ) * C u + rescale x (exp ℂ) * C v * PowerSeries.X := by
  rw [trial,mul_add,mul_assoc]

@[simp] theorem trial_zero (x u v : ℂ) :
    coeff 0 (rescale x (exp ℂ) * trial u v) = u := by
  rw [expand,map_add,coeff_zero_mul_X,coeff_mul_C,coeff_rescale]
  simp

@[simp] theorem trial_first (x u v : ℂ) :
    coeff 1 (rescale x (exp ℂ) * trial u v) = x*u+v := by
  rw [expand,map_add,coeff_succ_mul_X,coeff_mul_C,coeff_rescale,coeff_mul_C,coeff_rescale]
  norm_num

@[simp] theorem trial_second (x u v : ℂ) :
    coeff 2 (rescale x (exp ℂ) * trial u v) = x^2/2*u+x*v := by
  rw [expand,map_add,coeff_succ_mul_X,coeff_mul_C,coeff_rescale,coeff_mul_C,coeff_rescale]
  norm_num [Nat.factorial]
  ring_nf
  simp

end Hepta.Jet
namespace Hepta.Diagram
open Jet Matrix Finset Function

variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m)
  (a : ℂ →+ ℂ)

def valAt (i : Fin 5) (v : Deck m) := a ((g i).vec (D.row v))

def derivative (u : Deck m → ℂ) (v : Deck m) :=
  ∑ i, D.valAt a i v * u (D.perm i v)

def quad (u : Deck m → ℂ) (v : Deck m) :=
  ∑ i, D.valAt a i v ^ 2 / 2 * u (D.perm i v)

theorem evaluated (u w : Deck m → ℂ) (v : Deck m) :
    (D.matrix.map (Jet.eval a) *ᵥ (fun z => trial (u z) (w z))) v =
      ∑ i, PowerSeries.rescale (D.valAt a i v) (PowerSeries.exp ℂ) *
        trial (u (D.perm i v)) (w (D.perm i v)) := by
  classical
  simp only [mulVec,dotProduct,matrix,Matrix.of_apply,Matrix.map_apply,map_sum,
    apply_ite (Jet.eval a),eval_X,map_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [valAt]

variable {T U : Type} [Fintype T] {L : Layout 7}

/-- The Schur residual at order two, with any selected trial columns
and any linear observation that kills the zeroth-order image. -/
theorem quadratic_obstruction (u w : T → Deck m → ℂ)
    (P : (Deck m → ℂ) →ₗ[ℂ] (U → ℂ))
    (hP : ∀ x, P (D.angular ℂ *ᵥ x) = 0)
    (h₀ : ∀ t, D.angular ℂ *ᵥ u t = 0)
    (h₁ : ∀ t, D.derivative a (u t) + D.angular ℂ *ᵥ w t = 0) :
    (D.angular ℂ).rank +
      (Matrix.of fun i t => P (D.quad a (u t) + D.derivative a (w t)) i).rank ≤
    (D.matrix.map intoFrac).rank := by
  let V (t : T) (z) := trial (u t z) (w t z)
  have hp : ∀ x, P (D.matrix.map (PowerSeries.constantCoeff.comp (Jet.eval a)) *ᵥ x) = 0 := by
    rw [Jet.origin]; exact hP
  have hz (t v) (k : ℕ) (hk : k < 2) :
      PowerSeries.coeff k ((D.matrix.map (Jet.eval a) *ᵥ V t) v) = 0 := by
    unfold V
    rw [evaluated,map_sum]
    interval_cases k
    · simp only [trial_zero]
      rw [← angular_apply,h₀]; rfl
    · simp only [trial_first,sum_add_distrib]
      have h := congrFun (h₁ t) v
      rw [Pi.add_apply,angular_apply] at h
      exact h
  have he (t) : (fun i => PowerSeries.coeff 2 ((D.matrix.map (Jet.eval a) *ᵥ V t) i)) =
      D.quad a (u t) + D.derivative a (w t) := by
    funext i
    simp only [V,evaluated,map_sum,trial_second,sum_add_distrib,Pi.add_apply,quad,derivative]
  have h := extra D.matrix (Jet.eval a) (fun _ => 2) V P hp hz
  simp only [Jet.origin,he] at h
  exact h

theorem quadratic_budget (hg : L.realizes g) (h₇ : 7 ∣ m)
    (u w : T → Deck m → ℂ) (P : (Deck m → ℂ) →ₗ[ℂ] (U → ℂ))
    (hP : ∀ x, P (D.angular ℂ *ᵥ x) = 0)
    (h₀ : ∀ t, D.angular ℂ *ᵥ u t = 0)
    (h₁ : ∀ t, D.derivative a (u t) + D.angular ℂ *ᵥ w t = 0) :
    (Matrix.of fun i t => P (D.quad a (u t) + D.derivative a (w t)) i).rank +
       4 * groups m ≤ nullity (D.angular ℂ) := by
  have h := D.quadratic_obstruction a u w P hP h₀ h₁
  have ht := (D.kernel_bounds.{0} hg h₇).1
  have hc := rank_nullity (D.angular ℂ)
  have hr := rank_nullity (D.matrix.map intoFrac)
  omega

end Hepta.Diagram

