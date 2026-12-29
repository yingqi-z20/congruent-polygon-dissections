module
public import Hepta.ThirdEdge

@[expose] public section
noncomputable section
namespace Hepta.WeightMoment
open Function Finset Gr Rot AddMonoidAlgebra
open scoped ComplexConjugate

/-- Endpoint moment of bidegree (p,1). -/
def mixed (p : ℕ) : Mass →+ ℂ where
  toFun P := ∑ᶠ z, (P.coeff z:ℂ) * (z^p * conj z)
  map_zero' := by simp
  map_add' P Q := by
    have hf (T : Mass) : HasFiniteSupport (fun z => (T.coeff z:ℂ) * (z^p * conj z)) :=
      (T.coeff.hasFiniteSupport.comp (g := fun a : ℤ => (a:ℂ)) (by simp)).mul_left _
    simp only [coeff_add,add_apply,Int.cast_add,add_mul,finsum_add_distrib (hf P) (hf Q)]

theorem mixed_move (P : Mass) (k : ℕ) (t : ℂ) :
    mixed k (X t * P) = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset,
      (P.coeff z:ℂ) * ((z+t)^k * conj (z+t)) := by
  change (∑ᶠ z, ((X t * P).coeff z:ℂ) * (z^k * conj z)) = _
  rw [← finsum_comp_equiv (Equiv.addRight t)]
  simp only [Equiv.coe_addRight,shift_coeff,add_sub_cancel_right]
  exact on_support P.coeff.hasFiniteSupport _

theorem mixed_here (P : Mass) (k : ℕ) :
    mixed k P = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset, (P.coeff z:ℂ)*(z^k*conj z) :=
  on_support P.coeff.hasFiniteSupport _

theorem pure_here (P : Mass) (k : ℕ) :
    M k P = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset, (P.coeff z:ℂ)*z^k :=
  on_support P.coeff.hasFiniteSupport _

theorem move_01 {P : Mass} (h : M 0 P = 0) (t : ℂ) : mixed 0 (X t * P) = mixed 0 P := by
  have e : mixed 0 (X t * P) = mixed 0 P + conj t * M 0 P := by
    rw [mixed_move,mixed_here,pure_here,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [map_add]; ring
  rwa [h,mul_zero,add_zero] at e

theorem move_11 {P : Mass} (h : M 0 P = 0) (t : ℂ) :
    mixed 1 (X t * P) = mixed 1 P + t * mixed 0 P + conj t * M 1 P := by
  have e : mixed 1 (X t * P) = mixed 1 P + t * mixed 0 P + conj t * M 1 P +
      (t*conj t) * M 0 P := by
    rw [mixed_move]
    simp only [mixed_here,pure_here,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [map_add]; ring
  rwa [h,mul_zero,add_zero] at e

theorem move_21 {P : Mass} (h : M 0 P = 0) (t : ℂ) :
    mixed 2 (X t * P) = mixed 2 P + (2*t) * mixed 1 P + t^2 * mixed 0 P +
      conj t * M 2 P + (2*t*conj t) * M 1 P := by
  have e : mixed 2 (X t * P) = mixed 2 P + (2*t) * mixed 1 P + t^2 * mixed 0 P +
      conj t * M 2 P + (2*t*conj t) * M 1 P + (t^2*conj t)*M 0 P := by
    rw [mixed_move]
    simp only [mixed_here,pure_here,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [map_add]; ring
  rwa [h,mul_zero,add_zero] at e

def packet (L : Layout 7) (a : Placement) (b : Bool) (y : Circle) :=
  L.boundary 0 (a.perm (b,y))

def front (y : Circle) : Mass :=
  Hepta.edge (root 7) 0 * hit 7 y 0 + opp (root 7) 0 * hit 7 (-(y:ℂ)) 0

def readAt (L : Layout 7) (φ : Mass →+ ℂ) (j : ℕ) (b : Bool) :=
  ∑ᶠ y : Circle, wave j y * φ (L.boundary 0 (b,y))

def measureAt (L : Layout 7) (a : Placement) (b : Bool) (φ : Mass →+ ℂ) (j : ℕ) (c : ℂ)
    (y : Circle) := c * (wave j y * φ (packet L a b y))

def face (φ : Mass →+ ℂ) (j : ℕ) :=
  ∑ᶠ y : Circle, wave j y * φ (front y)

variable {g : Fin 5 → Placement} {L : Layout 7}

theorem packet_zero (L : Layout 7) (a b y) : M 0 (packet L a b y) = 0 :=
  M_tips_zero (L.shape.viewed _) (rayDir_ne (by decide) _)

theorem measure_finite (a b φ j c) : HasFiniteSupport (measureAt L a b φ j c) := by
  have hf : HasFiniteSupport (packet L a b) :=
    HasFiniteSupport.comp_of_injective (g := fun y => a.perm (b,y))
      (fun _ _ h => congrArg Prod.snd (a.perm.injective h))
      (L.shape.finite_views (rayDir_ne (by decide : 5 ≤ 7) 0))
  exact ((hf.comp (g:=φ) (map_zero _)).fun_mul_right _).fun_mul_right _

theorem read_shift (a b φ j c) : (∑ᶠ y, measureAt L a b φ j c y) =
    c * value a j (readAt L φ j) b := by
  let d := swapInv b a.u
  have hd : (d:ℂ) = alpha a b := by
    cases b <;> simp [d,alpha,Circle.coe_inv,Complex.inv_eq_conj (Circle.norm_coe _)]
  have he (y : Circle) : a.perm (b,y) = (b ^^ a.rev,y*d) := by
    cases b <;> cases hr : a.rev <;> simp [Placement.perm,follow,Equiv.prodShear,hr,d]
  rw [← finsum_comp_equiv (Equiv.mulRight d⁻¹),value,readAt,mul_finsum,mul_finsum]
  refine congrArg finsum (funext fun y => ?_)
  simp only [measureAt,packet,Equiv.coe_mulRight,he,inv_mul_cancel,mul_one,wave,Circle.coe_mul,
    Circle.coe_inv,mul_inv_rev,inv_inv,mul_pow,hd,mul_assoc]

theorem face_zero {j : ℕ} (h : ¬7 ∣ j) (φ : Mass →+ ℂ) : face φ j = 0 := by
  have hp (y : Circle) : front (r*y) = front y := by
    rw [front,front,Circle.coe_mul,← mul_neg]
    have h : (r:ℂ)^7 = 1 := by rw [← Circle.coe_pow,r_seven,Circle.coe_one]
    simp only [hit,mul_pow,h,one_mul]
  have he : face φ j = ((root 7)^j)⁻¹ * face φ j := by
    unfold face
    rw [mul_finsum,← finsum_comp_equiv (Equiv.mulLeft r)]
    refine congrArg finsum (funext fun y => ?_)
    simp only [Equiv.coe_mulLeft,hp,wave,Circle.coe_mul,mul_inv_rev,mul_pow,
      show (r:ℂ) = root 7 from rfl,inv_pow]
    ring
  have hm : (root 7)^j ≠ 1 := mt ((root_primitive (by decide : 0 < 7)).pow_eq_one_iff_dvd j).mp h
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,← he,sub_self] :
    (1-((root 7)^j)⁻¹)*face φ j = 0)).resolve_left
    (sub_ne_zero.mpr fun e => hm (inv_eq_one.mp e.symm))

end Hepta.WeightMoment

