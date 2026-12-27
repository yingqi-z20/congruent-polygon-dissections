module
public import Hepta.Frobenius
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset

/-! Push the endpoint equations through an additive projection, then reduce
the coefficients modulo five. A weight on the views permits a simultaneous
change of the two origins. No lattice or finiteness assumption on the angles
is needed for this step. -/
namespace ModFive

open AddMonoidAlgebra
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev R := AddMonoidAlgebra (ZMod 5) ℂ

def project (p : ℂ →+ ℂ) : Mass →+* R :=
  (mapRingHom ℂ (Int.castRingHom (ZMod 5))).comp (mapDomainRingHom ℤ p)

def Y (v : ℂ) : R := single v 1

theorem Y_inj : Injective Y := fun _ _ h =>
  Finsupp.single_left_injective one_ne_zero (congrArg (fun a : R => a.coeff) h)

@[simp] theorem Y_zero : Y 0 = 1 := one_def.symm
@[simp] theorem Y_mul (v w : ℂ) : Y v * Y w = Y (v+w) := by simp [Y,single_mul_single]
@[simp] theorem proj_X (p) (v) : project p (X v) = Y (p v) := by
  simp [project,X,Y,mapDomainRingHom_apply,mapDomain_single,mapRingHom_single]

def aug : R →+* ZMod 5 := liftNCRingHom (RingHom.id _) 1 (fun _ _ => Commute.all ..)
@[simp] theorem aug_Y (v) : aug (Y v) = 1 := by simp [aug,Y,liftNCRingHom_single]

theorem five : (5 : R) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (singleZeroRingHom : ZMod 5 →+* R) (show (5 : ZMod 5) = 0 by decide)

variable {g : Fin 5 → Placement} {L : Layout 7} {p : ℂ →+ ℂ} {b c : View → R}

def Fits (g : Fin 5 → Placement) (p : ℂ →+ ℂ) (b c : View → R) :=
  ∀ (i : Fin 5) (v : View), b v * Y (p ((g i).vec v)) = c ((g i).perm v)

theorem cancel (h : Fits g p b c) {F : View → Mass} (hf : HasFiniteSupport F) :
    (∑ᶠ v : View, b v * project p
      (act (fun i => (g i).perm) (fun i => (g i).vec) F v)) = 0 := by
  let A := fun v => c v * project p (F v)
  have hfin : HasFiniteSupport A := (hf.comp (map_zero (project p))).fun_mul_right c
  have he (v : View) : b v * project p
      (act (fun i => (g i).perm) (fun i => (g i).vec) F v) = ∑ i, A ((g i).perm v) := by
    simp only [act, map_sum, map_mul, mul_sum, proj_X, ← mul_assoc, h _ _, A]
  simp_rw [he]
  have hs (i) (_ : i ∈ univ) : HasFiniteSupport (fun v => A ((g i).perm v)) :=
    HasFiniteSupport.comp_of_injective (g := (g i).perm) (f := A) (g i).perm.injective hfin
  rw [finsum_sum_comm univ (fun v i => A ((g i).perm v)) hs]
  have eq (i) : (∑ᶠ v, A ((g i).perm v)) = ∑ᶠ v, A v := finsum_comp_equiv (g i).perm
  simp_rw [eq]
  simp [nsmul_eq_mul,five]

abbrev plus (v : View) := hit 7 v.2 0
abbrev negView : Equiv.Perm View := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)

theorem plus_finite : HasFiniteSupport plus := by
  have h := (hit_count (by decide : 0 < 7) (root_primitive (by decide)) (fun _ => 0)).1
  apply (Set.finite_univ.prod h).subset
  intro v hv
  refine ⟨Set.mem_univ _, ?_⟩
  by_cases he : (v.2:ℂ)^7 = 1
  · change weight (hit 7 v.2 0) ≠ 0
    simp [hit,he]
  · exact (hv (by simp [plus, hit, he])).elim

def test (p : ℂ →+ ℂ) (b : View → R) (F : View → Mass) :=
  ∑ᶠ v, b v * project p (F v)

theorem test_finite (p : ℂ →+ ℂ) (b : View → R) {F : View → Mass} (hf : HasFiniteSupport F) :
    HasFiniteSupport (fun v => b v * project p (F v)) :=
  (hf.comp (map_zero (project p))).fun_mul_right b

theorem projected (hg : L.realizes g) (h : Fits g p b c) (j : ℕ) :
    project p (edge (root 7) j) * test p b plus +
    project p (opp (root 7) j) * test p b (plus ∘ negView) = 0 := by
  have eq := cancel h (F := L.boundary j) (L.shape.finite_views (rayDir_ne (by decide : 5 ≤ 7) j))
  simp_rw [L.equation hg j] at eq
  unfold test
  have hm : HasFiniteSupport (plus ∘ negView) := plus_finite.comp_of_injective negView.injective
  rw [mul_finsum, mul_finsum, ← finsum_add_distrib ((test_finite p b plus_finite).fun_mul_right _)
      ((test_finite p b hm).fun_mul_right _)]
  refine Eq.trans (congrArg (fun f : View → R => ∑ᶠ v, f v) (funext fun v => ?_)) eq
  change _ * (b v * project p (hit 7 v.2 0)) + _ * (b v * project p (hit 7 (-v.2) 0)) = _
  simp only [map_add,map_mul]
  ring

end ModFive
end Hepta
