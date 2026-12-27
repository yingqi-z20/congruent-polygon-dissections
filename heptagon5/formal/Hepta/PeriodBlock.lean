module
public import Hepta.FiniteAngles
public import Hepta.OrderChoice

@[expose] public section
noncomputable section
namespace Hepta
open Complex Finset
open scoped ComplexConjugate

variable {L : Layout 7} {g : Fin 5 → Placement} {m : ℕ}

def HasPeriod (g : Fin 5 → Placement) (m : ℕ) :=
  ∀ i j, (g i).rev = (g j).rev → (g i).u^m = (g j).u^m

theorem Layout.period_iff (he : ∀ i z, (g i).atPt z = L.f i z) :
    L.Period m ↔ HasPeriod g m := by
  constructor
  · intro h i j hr
    let u := (g i).u / (g j).u
    let t := (g i).t - u * (g j).t
    have e (z) : L.f i z = t + u * L.f j z := by
      rw [← he,← he,Placement.atPt,Placement.atPt,hr,mul_add,← mul_assoc,
        ← Circle.coe_mul,show u*(g j).u = (g i).u from div_mul_cancel ..]
      dsimp [t]
      abel
    exact div_eq_one.mp ((div_pow (g i).u (g j).u m).symm.trans (h _ _ _ _ e))
  · intro h i j t a e
    obtain ⟨hr,hu⟩ := Placement.relative (g := g i) (h := g j) (u := a) (t := t)
      (fun z => by rw [he,he,e])
    have eq := h j i hr
    rw [hu,mul_pow] at eq
    exact mul_right_cancel (eq.trans (one_mul _).symm)

theorem HasPeriod.grades (hp : HasPeriod g m) (hm : 0 < m) (d : Rate) : Gr.constantGrades g d := by
  intro i j e
  have he := congrArg d.val (hp i j e)
  rw [d.pow,d.pow] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') he

namespace Gr
open Num

def normCoeffs (g : Fin 5 → Placement) (u : Bool → Circle) (i : Fin 5) :=
  (g i).u / u (g i).rev

theorem normalized (hg : L.realizes g) (h : HasPeriod g m) :
    ∃ u : Bool → Circle, ∀ i, (normCoeffs g u i) ^ m = 1 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := L.both_signs hg
  refine ⟨fun b => if b then (g j).u else (g i).u,fun k => ?_⟩
  rw [normCoeffs,div_pow,div_eq_one]
  split
  · next e => exact h k j (e.trans hj.symm)
  · next e => exact h k i ((Bool.eq_false_iff.mpr e).trans hi.symm)

theorem in_field {a : Fin 5 → Circle} (hm : 0 < m) (h : ∀ i, a i ^ m = 1) :
    ∃ f : Fin 5 → Cyc m, (∀ i, f i ^ m = 1) ∧ ∀ i, (f i:ℂ) = ↑(a i) := by
  have e (i) : (a i:ℂ) ^ m = 1 := by rw [← Circle.coe_pow,h,Circle.coe_one]
  refine ⟨fun i => ⟨_,mem_cyc hm (e i)⟩,fun i => Subtype.ext ?_,fun i => rfl⟩
  simpa using e i

theorem block_squared (d : Rate) (k : ℕ) (b : Bool)
    {u : Bool → Circle} {f : Fin 5 → Cyc m}
    (hm : 0 < m) (h : ∀ i, normCoeffs g u i ^ m = 1)
    (hf : ∀ i, (f i:ℂ) = ↑(normCoeffs g u i)) :
    N (block g (wave d k) b) = scalar ↑(sqSum (part g b) (raise f k)) := by
  let a := normCoeffs g u
  let τ := wave d k
  have ha (i) : τ (a i) = scalar ((f i:ℂ)^k) := by
    rw [hf]
    change AddMonoidAlgebra.single (d (a i)) ((a i:ℂ)^k) = _
    rw [d.torsion hm (h i)]
    rfl
  have hb (i) : dagger (τ (a i)) = scalar (((f i:ℂ)^k)⁻¹) := by
    rw [dagger_of_pulse (wave_pulse d k),hf]
    change AddMonoidAlgebra.single (d (a i)⁻¹) ((((a i)⁻¹:Circle):ℂ)^k) = _
    rw [d.inv,d.torsion hm (h i),neg_zero,Circle.coe_inv,inv_pow]
    rfl
  have he : block g τ b = (∑ i ∈ part g b, τ (a i)) * τ (u b) := by
    rw [block,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← map_mul]
    simp [a,normCoeffs,mem_part.mp hi]
  change N (block g τ b) = _
  rw [N,he,map_mul,mul_mul_mul_comm,show τ (u b) * dagger (τ (u b)) = 1 from wave_pulse d k (u b),mul_one,map_sum]
  simp only [hb]
  simp only [ha,sqSum,raise]
  push_cast
  simp only [map_mul,map_sum]


theorem stationary {d : Rate} {k : ℕ} {u : Bool → Circle} {f : Fin 5 → Cyc m}
    (hm : 0 < m) (h : ∀ i, normCoeffs g u i ^ m = 1)
    (hf : ∀ i, (f i:ℂ) = ↑(normCoeffs g u i)) :
    det g (wave d k) = 0 ↔
      sqSum (part g false) (raise f k) = sqSum (part g true) (raise f k) := by
  rw [det,sub_eq_zero,block_squared d k false hm h hf,block_squared d k true hm h hf]
  constructor
  · intro e
    exact Subtype.ext (by simpa using congrArg evalOne e)
  · exact fun he => by rw [he]

theorem propagate (hg : L.realizes g) (hm : 0 < m) (hp : HasPeriod g m)
    (h3 : ¬3 ∣ m) (h4 : ¬4 ∣ m) {d : Rate} {k : ℕ} (hd : det g (wave d k) = 0)
    (e : Rate) : det g (wave e (k*7)) = 0 := by
  obtain ⟨u,hu⟩ := normalized hg hp
  obtain ⟨f,hf,he⟩ := in_field hm hu
  have := cyc_ext hm
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ (Cyc m)
  have h := (stationary hm hu he).mp hd
  have ht (i) : (raise f k i)^m = 1 := by rw [raise,pow_right_comm,hf,one_pow]
  have hc : (part g false).card + (part g true).card = 5 := by
    rw [← compl_part,card_add_card_compl,Fintype.card_fin]
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := L.both_signs hg
  have h' := (lift_or_four hm h3 ht hc ⟨i,mem_part.mpr hi⟩ ⟨j,mem_part.mpr hj⟩ h).resolve_right h4
  rw [stationary hm hu he]
  rw [show raise f (k*7) = raise (raise f k) 7 from funext fun i => pow_mul (f i) k 7]
  exact h'

end Gr
end Hepta
