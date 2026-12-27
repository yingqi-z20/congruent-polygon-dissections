/- Generalization of the clearing argument from RegThree/Mass.lean and
   RegThree/Endpoint.lean of dtq1997/polygon-dissection, Apache-2.0.
   Rewritten for a sum indexed by Fin 5. See NOTICE and LICENSE. -/
module

public import Hepta.Views
public import Hepta.Moments

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset
variable {Y : Type*} {a : Fin 5 → Equiv.Perm Y} {s : Fin 5 → Y → ℂ}

def act (a : Fin 5 → Equiv.Perm Y) (s : Fin 5 → Y → ℂ) (W : Y → Mass) (y : Y) : Mass :=
  ∑ i, X (s i y) * W (a i y)

structure Kernel (a : Fin 5 → Equiv.Perm Y) (s : Fin 5 → Y → ℂ) (W : Y → Mass) : Prop where
  finite : HasFiniteSupport W
  live : W ≠ 0
  step : ∀ y, act a s W y = 0

theorem act_sub (D E : Mass) (U V : Y → Mass) (y : Y) :
    act a s (fun z => D * U z - E * V z) y = D * act a s U y - E * act a s V y := by
  simp only [act, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem total_dvd {Z C : Y → Mass} (hf : HasFiniteSupport Z)
    (he : ∀ y, act a s Z y = C y) : 5 ∣ ∑ᶠ y, weight (C y) := by
  let g := weight ∘ Z
  have hg : HasFiniteSupport g := hf.comp (map_zero weight)
  have e (y) : weight (C y) = ∑ i, g (a i y) := by simp [← he y, act, g]
  have ht (i : Fin 5) (_ : i ∈ univ) : HasFiniteSupport (fun y => g (a i y)) :=
    HasFiniteSupport.comp_of_injective (f := g) (g := a i) (a i).injective hg
  simp_rw [e]
  rw [finsum_sum_comm univ (fun y i => g (a i y)) ht]
  have eq (i) : (∑ᶠ y, g (a i y)) = ∑ᶠ y, g y := finsum_comp_equiv (a i)
  simp_rw [eq]
  exact ⟨∑ᶠ y, g y, by simp⟩

theorem kernel_of_minors {I : Type*} {D : I → Mass} {N : I → Y → Mass} {C : Y → Mass} {i : I}
    (hd : D i ≠ 0) (hc : Clears D (D i)) (hC : ¬5 ∣ ∑ᶠ y, weight (C y))
    (hf : ∀ j, HasFiniteSupport (N j)) (he : ∀ j y, act a s (N j) y = D j * C y) :
    ∃ W, Kernel a s W := by
  let W := fun j y => D i * N j y - D j * N i y
  by_cases hl : ∃ j, W j ≠ 0
  · obtain ⟨j,hj⟩ := hl
    refine ⟨W j, ((hf j).fun_mul_right (fun _ => D i)).fun_sub
      ((hf i).fun_mul_right (fun _ => D j)),hj,fun y => ?_⟩
    unfold W; rw [act_sub,he,he]; ring
  push Not at hl
  have hdiv (y) := hc (N i y) fun j =>
    (show D i ∣ D j * N i y from ⟨N j y,(sub_eq_zero.mp (congrFun (hl j) y)).symm⟩)
  choose Z hZ using hdiv
  have hfZ : HasFiniteSupport Z := by
    apply HasFiniteSupport.of_comp (f := fun z => D i*z) _ (mul_zero _) (mul_right_injective₀ hd)
    rw [show (fun z => D i*z) ∘ Z = N i from (funext hZ).symm]
    exact hf i
  apply False.elim ∘ hC
  apply total_dvd (a := a) (s := s) hfZ
  intro y
  apply mul_left_cancel₀ hd
  rw [← he i y]
  simp only [act,mul_sum,hZ, mul_left_comm (X _) (D i)]

theorem endpoint_kernel {F : ℕ → Y → Mass} {A B : Y → Mass}
    (ht : ¬5 ∣ ∑ᶠ y, weight (A y + B y))
    (hf : ∀ j, HasFiniteSupport (F j))
    (he : ∀ j y, act a s (F j) y = edge (root 7) j*A y + opp (root 7) j*B y) :
    ∃ W, Kernel a s W := by
  let r := root 7
  let H := fun j => opp r j - edge r j
  let N := fun j y => H (j+1) * F j y - H j * F (j+1) y
  obtain ⟨hd,hc⟩ := minor_primitive (by decide : 5 ≤ 7) (by decide) (root_primitive (by decide))
  apply kernel_of_minors (N := N) (C := fun y => A y+B y) hd hc ht
  · exact fun j => ((hf j).fun_mul_right _).fun_sub ((hf (j+1)).fun_mul_right _)
  · intro j y
    unfold N
    rw [act_sub,he,he]
    unfold H r minor
    ring

/-- The ordinary (unshifted) incidence operator must have a nontrivial
    kernel on functions of finite support, even when Y is infinite. -/
theorem Kernel.angular {W : Y → Mass} (h : Kernel a s W) :
    ∃ f : Y → ℂ, HasFiniteSupport f ∧ f ≠ 0 ∧ ∀ y, ∑ i, f (a i y) = 0 := by
  classical
  let m := fun k y => moment k (W y).coeff
  have hn : ∃ k, m k ≠ 0 := by
    by_contra! hall
    apply h.live
    funext y
    apply AddMonoidAlgebra.ext
    exact Finsupp.ext (congrFun (moment_eq_zero (W y).coeff.hasFiniteSupport
      (fun j => congrFun (hall j) y)))
  let k := Nat.find hn
  refine ⟨m k, h.finite.comp (g := fun p : Mass => moment k p.coeff) (by simp [AddMonoidAlgebra.coeff_zero]),
    Nat.find_spec hn, fun y => ?_⟩
  have hlow (i : Fin 5) (j : ℕ) (hj : j < k) : moment j (W (a i y)).coeff = 0 :=
    congrFun (not_not.mp (Nat.find_min hn hj)) _
  let w := fun (i : Fin 5) (z : ℂ) => (W (a i y)).coeff (z - s i y)
  have hf (i) : HasFiniteSupport (w i) :=
    (W _).coeff.hasFiniteSupport.comp_of_injective (Equiv.subRight (s i y)).injective
  have H (i) : m k (a i y) = moment k (w i) :=
    (moment_shift (W _).coeff.hasFiniteSupport (hlow i) (s i y)).symm
  have he (z) : ∑ i, w i z = 0 := by
    have hy := congrArg (fun p : Mass => p.coeff z) (h.step y)
    simpa only [act, AddMonoidAlgebra.coeff_sum, _root_.sum_apply, shift_coeff,
      AddMonoidAlgebra.coeff_zero, zero_apply] using hy
  simp_rw [H, moment]
  rw [sum_finsum_comm univ (fun i z => (w i z : ℂ) * z ^ k)
    (fun i _ => ((hf i).comp (g := fun t : ℤ => (t : ℂ)) (by simp)).mul_left (fun z => z^k))]
  simp [← sum_mul, ← Int.cast_sum, he]
end Hepta
