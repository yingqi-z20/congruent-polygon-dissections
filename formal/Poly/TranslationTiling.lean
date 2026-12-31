module

public import Poly.TranslationBoundary
public import Poly.TranslationHeight
public import Poly.Tiling

@[expose] public section

/-! A family of tilings is added with multiplicity. Images from distinct
tilings may overlap. Only the pieces of each tiling must be interior-disjoint.
In the single-frame specialization the prototypes need not be congruent. -/

noncomputable section
namespace Poly.Translation
open Hepta Set Finset

variable {n p : ℕ} {ι κ γ : Type*}

/-- Multiplicity of a label, with the cardinality taken in the given
index type. No decidable equality on the shapes is needed. -/
def mult (f : ι → κ) (a : κ) := Nat.card {i // f i = a}

variable [Fintype ι] [Fintype κ] [Fintype γ]

private theorem tips_sum (hn : 3 ≤ n) (u : Circle) (Q : ι → Set ℂ) (t : ι → ℂ)
    (hQ : ∀ i, Region (Q i))
    (T : Tiling (frame n u) (fun i => shift (t i) (Q i))) (j : ℕ) :
    ∑ i, X (t i) * tips (Q i) (rayDir n j) =
      (if (u:ℂ)^n = 1 then edge (root n) j else 0) +
      (if (u:ℂ)^n = (-1:ℂ)^n then opp (root n) j else 0) := by
  have hd := ray_ne hn j
  apply AddMonoidAlgebra.ext
  ext z
  have hr (i) : Region (shift (t i) (Q i)) := (hQ i).image (IsometryEquiv.addLeft (t i))
  rw [← outer hn,← sum_tip _ hr T.apart T.cover z hd,AddMonoidAlgebra.coeff_sum,
    _root_.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [shift_coeff,(hQ i).coeff hd,tip_shift]

private theorem sum_at (f : γ → ℂ) (a : ℂ) (w : Mass) :
    (∑ g, if f g = a then w else 0) = (mult f a : Mass) * w := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mult,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Accumulate several frames and regroup their pieces into translation
classes. Each frame uses the radius-one normalization. -/
theorem bound_of_views (hn : 3 ≤ n) (hp : p.Prime)
    (y : γ → Circle) (f : γ × ι → κ) (Q : κ → Set ℂ) (t : γ × ι → ℂ)
    (hQ : ∀ a, Region (Q a))
    (T : ∀ g, Tiling (frame n (y g)) (fun i => shift (t (g,i)) (Q (f (g,i)))))
    (hm : ∀ a, p ∣ mult f a)
    (hs : ¬ p ∣ mult (fun g => (y g:ℂ)^n) 1)
    (ht : mult (fun g => (y g:ℂ)^n) ((-1:ℂ)^n) = 0 ∨
      mult (fun g => (y g:ℂ)^n) ((-1:ℂ)^n) = mult (fun g => (y g:ℂ)^n) 1) :
    bound n ≤ Fintype.card κ := by
  classical
  let A (a : κ) := ∑ w : {w // f w = a}, X (t w.val)
  let B (j : Fin n) (a : κ) := tips (Q a) (rayDir n j.val)
  apply bound_of_equations (by omega : 0 < n) hp hs ht A B
  · intro a
    simp only [A,map_sum,residue_X,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [ZMod.natCast_eq_zero_iff,← Nat.card_eq_fintype_card]
    exact hm a
  intro j
  calc
    ∑ a, A a * B j a =
        ∑ a, ∑ w : {w // f w = a}, X (t w.val) * B j (f w.val) := by
      apply sum_congr rfl
      intro a _
      rw [show A a = ∑ w : {w // f w = a}, X (t w.val) from rfl,sum_mul]
      exact sum_congr rfl fun w _ => by rw [w.property]
    _ = ∑ w : γ × ι, X (t w) * B j (f w) :=
      Fintype.sum_fiberwise f (fun w => X (t w) * B j (f w))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have he (g : γ) := tips_sum hn (y g) (fun i => Q (f (g,i))) (fun i => t (g,i))
        (fun _ => hQ _) (T g) j.val
      simp only [B,he,sum_add_distrib]
      rw [sum_at (fun g => (y g:ℂ)^n),sum_at (fun g => (y g:ℂ)^n)]

/-- Main theorem for arbitrary prototypes and any finite labeling of the
pieces. A label may be used for disjoint copies of a disconnected region. -/
theorem classes (hn : 3 ≤ n) (hp : p.Prime) (f : ι → κ) (Q : κ → Set ℂ) (t : ι → ℂ)
    (hQ : ∀ a, Region (Q a)) (T : Tiling (frame n 1) (fun i => shift (t i) (Q (f i))))
    (hm : ∀ a, p ∣ mult f a) :
    bound n ≤ Fintype.card κ := by
  have he (a : κ) : mult (fun w : Unit × ι => f w.2) a = mult f a :=
    Nat.card_congr ⟨fun w => ⟨w.val.2,w.property⟩,fun w => ⟨((),w.val),w.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hone : mult (fun _ : Unit => (1:ℂ)^n) 1 = 1 := by
    simp [mult, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply bound_of_views hn hp (fun _ : Unit => 1) (fun w => f w.2) Q (fun w => t w.2)
    hQ (fun _ => T) (fun a => by rw [he]; exact hm a)
  · simpa only [Circle.coe_one,hone] using hp.not_dvd_one
  · simp only [Circle.coe_one]
    by_cases he' : (-1:ℂ)^n = 1
    · exact .inr (by rw [he'])
    left
    have : IsEmpty {u : Unit // (1:ℂ)^n = (-1:ℂ)^n} :=
      ⟨fun u => he' (u.property.symm.trans (one_pow n))⟩
    exact Nat.card_of_isEmpty

/-- The original statement, indexed first by prototype and then by copy.
The multiplicities may differ and even the prototypes may repeat. -/
theorem prototypes (hn : 3 ≤ n) (hp : p.Prime) {r : ℕ}
    (m : Fin r → ℕ) (Q : Fin r → Set ℂ) (t : (i : Fin r) → Fin (m i) → ℂ)
    (hQ : ∀ i, Region (Q i))
    (T : Tiling (frame n 1)
      (fun w : (i : Fin r) × Fin (m i) => shift (t w.1 w.2) (Q w.1)))
    (hm : ∀ i, p ∣ m i) : bound n ≤ r := by
  let f : ((i : Fin r) × Fin (m i)) → Fin r := Sigma.fst
  have hf (a : Fin r) : mult f a = m a := by
    let e : {w // f w = a} ≃ Fin (m a) :=
      { toFun := fun w => cast (congrArg (fun i => Fin (m i)) w.property) w.val.2
        invFun := fun j => ⟨⟨a,j⟩,rfl⟩
        left_inv := by
          rintro ⟨⟨i,j⟩,h⟩
          change i = a at h
          subst i
          rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_fin _)
  simpa only [Fintype.card_fin] using classes hn hp f Q
    (fun w => t w.1 w.2) hQ T (fun i => by rw [hf]; exact hm i)

/-- If each *used* class has multiplicity divisible by p, there are at
least p times the lower bound many pieces. -/
theorem pieces (hn : 3 ≤ n) (hp : p.Prime) (f : ι → κ) (Q : κ → Set ℂ) (t : ι → ℂ)
    (hQ : ∀ a, Region (Q a)) (T : Tiling (frame n 1) (fun i => shift (t i) (Q (f i))))
    (hm : ∀ a, p ∣ mult f a) (hf : Function.Surjective f) :
    p * bound n ≤ Fintype.card ι := by
  classical
  have hle := Nat.mul_le_mul_left p (classes hn hp f Q t hQ T hm)
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at hc
  rw [← hc]
  refine hle.trans ?_
  rw [Nat.mul_comm,← smul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro a _
  obtain ⟨i,hi⟩ := hf a
  have : Nonempty {i // f i = a} := ⟨⟨i,hi⟩⟩
  apply Nat.le_of_dvd Fintype.card_pos
  rw [← Nat.card_eq_fintype_card]
  exact hm a

end Poly.Translation
