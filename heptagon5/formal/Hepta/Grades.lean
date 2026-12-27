module
public import Hepta.Rate

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Function Finset AddMonoidAlgebra Complex
open scoped ComplexConjugate

/-! The exponents are rational. Every individual calculation uses
only a finitely generated subgroup. We work in the whole ring. -/
abbrev R := AddMonoidAlgebra ℂ ℚ

def dagger : R →+* R := (mapRingHom ℚ (starRingEnd ℂ)).comp
  (mapDomainRingHom ℂ (-(AddMonoidHom.id ℚ)))

@[simp] theorem dagger_single (d : ℚ) (z : ℂ) :
    dagger (single d z) = single (-d) (conj z) := by
  simp [dagger,mapDomainRingHom_apply,mapDomain_single,mapRingHom_single]

@[simp] theorem dagger_dagger (x : R) : dagger (dagger x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp
  | add a b ha hb => simp [ha,hb]

def At (x : R) (d : ℚ) := ∃ z, x = single d z

variable {x y : R} {d e : ℚ}
theorem at_zero (d : ℚ) : At 0 d := ⟨0, by simp⟩
theorem at_one : At 1 0 := ⟨1, one_def⟩
theorem At.neg (h : At x d) : At (-x) d := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨-z,by simp⟩

theorem At.add (h : At x d) (g : At y d) : At (x+y) d := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨z+w,(single_add ..).symm⟩

theorem At.sub (h : At x d) (g : At y d) : At (x-y) d := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem At.mul (h : At x d) (g : At y e) : At (x*y) (d+e) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨z*w,single_mul_single ..⟩

theorem At.dag (h : At x d) : At (dagger x) (-d) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨_,dagger_single ..⟩

theorem At.self (h : At x d) : single d (x.coeff d) = x := by
  obtain ⟨z,rfl⟩ := h
  simp

theorem At.off (h : At x d) (hne : e ≠ d) : x.coeff e = 0 := by
  obtain ⟨z,rfl⟩ := h
  simp [hne]

theorem At.same (h : At x d) (g : At x e) (hx : x ≠ 0) : d = e := by
  by_contra hn
  exact hx (by rw [← h.self,g.off hn]; simp)

theorem At.unit (h : At x d) (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨z,rfl⟩ := h
  have hn : z ≠ 0 := by intro e; simp [e] at hx
  exact ⟨⟨_,single (-d) z⁻¹,by simp [single_mul_single,hn,← one_def],
    by simp [single_mul_single,hn,← one_def]⟩,rfl⟩

theorem At.of_support (h : ∀ e ∈ x.coeff.support, e = d) : At x d := by
  refine ⟨x.coeff d,?_⟩
  apply AddMonoidAlgebra.ext
  ext z
  by_cases he : z = d
  · simp [he]
  · have hz : x.coeff z = 0 := by_contra (fun h' => he (h z (Finsupp.mem_support_iff.mpr h')))
    simp [he,hz]

theorem at_of_unit (hx : IsUnit x) : ∃ d, At x d := by
  obtain ⟨⟨x,y,hxy,_⟩,rfl⟩ := hx
  have h₁ : x.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff,Ne,coeff_eq_zero]
    exact left_ne_zero_of_mul_eq_one hxy
  have h₂ : y.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff,Ne,coeff_eq_zero]
    exact right_ne_zero_of_mul_eq_one hxy
  have hu {a b} (ha : a ∈ x.coeff.support) (hb : b ∈ y.coeff.support)
      (h : UniqueAdd x.coeff.support y.coeff.support a b) : a+b = 0 := by
    by_contra hne
    have he := coeff_mul_add_of_uniqueAdd h
    rw [hxy,one_def,coeff_single,Finsupp.single_eq_of_ne hne] at he
    exact (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)) he.symm
  have hm := hu (min'_mem _ h₁) (min'_mem _ h₂) (by
    intro a b ha hb he
    have h₃ := min'_le _ a ha
    have h₄ := min'_le _ b hb
    constructor <;> linarith)
  have hM := hu (max'_mem _ h₁) (max'_mem _ h₂) (by
    intro a b ha hb he
    have h₃ := le_max' _ a ha
    have h₄ := le_max' _ b hb
    constructor <;> linarith)
  refine ⟨_,At.of_support (d := x.coeff.support.min' h₁) ?_⟩
  intro z hz
  change z ∈ x.coeff.support at hz
  have h₃ := min'_le _ z hz
  have h₄ := le_max' _ z hz
  have h₅ := min'_le _ _ (max'_mem _ h₂)
  linarith

theorem at_zero_of_self (hx : IsUnit x) (he : dagger x = x) : At x 0 := by
  obtain ⟨d,hd⟩ := at_of_unit hx
  have h := hd.dag
  rw [he] at h
  have e := hd.same h hx.ne_zero
  rw [show d = 0 by linarith] at hd
  exact hd

def Pulse (x : R) := x * dagger x = 1

theorem Pulse.unit (h : Pulse x) : IsUnit x := ⟨⟨x,dagger x,h,(mul_comm ..).trans h⟩,rfl⟩
theorem Pulse.ne (h : Pulse x) : x ≠ 0 := h.unit.ne_zero
theorem Pulse.neg (h : Pulse x) : Pulse (-x) := by simp [Pulse,show x * dagger x = 1 from h]
theorem Pulse.dag (h : Pulse x) : Pulse (dagger x) := by
  rw [Pulse,dagger_dagger,mul_comm]
  exact h
theorem Pulse.mul (h : Pulse x) (g : Pulse y) : Pulse (x*y) := by
  rw [Pulse,map_mul,mul_mul_mul_comm,show x * dagger x = 1 from h,show y * dagger y = 1 from g,one_mul]
theorem Pulse.pow (h : Pulse x) (k : ℕ) : Pulse (x^k) := by
  rw [Pulse,map_pow,← mul_pow,show x * dagger x = 1 from h,one_pow]

end Hepta.Gr
