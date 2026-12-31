module

public import Poly.SignedUniformFrame

@[expose] public section

/-! Extract finite data independent of n. Only the signs of the oriented
templates may change as n varies. Each sign has absolute value at most one. -/

noncomputable section
namespace Poly.Signed.Uniform
open Set Hepta Complex Winding

variable {Γ : AddSubgroup ℂ} {m p q : ℕ} {s : ℂ}

def orient (n : ℕ) (a b c : Vec) : ℤ :=
  sign (det (atOrder n b - atOrder n a) (atOrder n c - atOrder n a))

theorem orient_shift (n : ℕ) (a b c t : Vec) :
    orient n (a+t) (b+t) (c+t) = orient n a b c := by
  simp only [orient,map_add,add_sub_add_right_eq_sub]

theorem orient_bound (n : ℕ) (a b c : Vec) : |orient n a b c| ≤ 1 := by
  unfold orient sign
  split_ifs <;> norm_num

theorem raw_apply (i : Order m) (a b c : Vec) :
    raw m a b c i = orient i.val a b c • project ⊥ (orbit i.val
      (chi (tri (atOrder i.val a) (atOrder i.val b) (atOrder i.val c)))) := by
  rw [raw,A,map_zsmul,piece,sumRot_project]
  rfl

theorem atOrder_mem (i : Order m) {v : Vec} (hv : v ∈ (lattice m s).prod (lattice m s)) :
    atOrder i.val v ∈ lattice i.val s := by
  have h := lattice_mono (show 0 < i.val by have := i.property.1; omega) i.property.2 s
  exact (lattice i.val s).add_mem (h hv.1) (lattice_stable i.val s (h hv.2))

def Template.jump (u : Template (lattice m s)) (i : Order m) : Jump (lattice i.val s) :=
  ⟨atOrder i.val u.a,atOrder i.val u.b,atOrder i.val u.c,atOrder i.val u.t,atOrder_mem i u.mem⟩

theorem Template.diff_eq (u : Template (lattice m s)) (i : Order m) :
    u.diff m i = project ⊥ (orient i.val u.a u.b u.c • orbit i.val (u.jump i).diff) := by
  rw [diff,Pi.sub_apply,raw_apply,raw_apply,orient_shift,map_zsmul,Jump.diff,map_sub,map_sub,
    zsmul_sub]
  simp only [jump,map_add]

theorem defect_apply (p q : ℕ) (i : Order m) :
    defect m p q i = project ⊥ (imbalance i.val p q) := by
  rw [defect,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,frames,frames,imbalance,annulus,
    chi_diff (frame_subset i.property.1 (radius_ge p q)),map_sub,map_nsmul,map_nsmul,
    map_sub,nsmul_sub,add_nsmul,piece,piece]
  abel

/-- The whole list of templates and its integer weights are chosen
before the polygon order. Each actual weight is in {-1,0,1}. -/
theorem uniform_identity (hm : 0 < m) (he : Even m) (hq : 0 < q)
    (hc : (multiplier p q : ℂ) ∈ coeff m) (ha : small q ∈ lattice m s) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Template (lattice m s)) (c : ι → ℤ),
      (∀ k, |c k| = 1) ∧ ∀ i : Order m,
        Off (fun z => (p:ℤ)*chi (frame i.val 1) z - (q:ℤ)*chi (annulus i.val p q) z =
          ∑ k, (c k * orient i.val (u k).a (u k).b (u k).c) * ((u k).jump i).term i.val z) := by
  obtain ⟨I,t,u,c,hc',h⟩ := representation (defect_mem hm he (lattice_stable m s) hq hc ha)
  refine ⟨I,t,u,c,hc',fun i => ?_⟩
  have hi := congrFun h i
  rw [defect_apply,Finset.sum_apply] at hi
  simp only [Pi.smul_apply,Template.diff_eq,← map_zsmul (project ⊥),← mul_zsmul,← map_sum (project ⊥)] at hi
  have hf := project_eq.mp hi
  rw [sup_bot_eq] at hf
  refine Off.mono hf ?_
  intro z hz
  rw [Pi.sub_apply,sub_eq_zero] at hz
  simp only [imbalance,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,Jump.term_eq] at hz
  simpa only [nsmul_eq_mul,zsmul_eq_mul,Int.cast_id] using hz

end Poly.Signed.Uniform
