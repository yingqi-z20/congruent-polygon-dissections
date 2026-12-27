module
public import Hepta.AdjoinValues

@[expose] public section
noncomputable section
namespace Hepta.Height
open Function MvPolynomial Finset Module

variable {R K I J H : Type*} [CommRing R] [Field K] [Fintype I] [Fintype J] [Fintype H]

theorem linear_relations (U : H → I → R) (a : H → R)
    (q : Ideal R)
    (hq : ∀ z, algebraMap R (generated R (fun i => form (U i))) z ∈
      Ideal.span (Set.range (relation (fun i => form (U i)) a)) → z ∈ q)
    (w : H → R) (he : ∑ i, w i • U i = 0) : ∑ i, w i * a i ∈ q := by
  let Y := fun i => form (U i)
  let T := generated R Y
  let B := Ideal.span (Set.range (relation Y a))
  let j := algebraMap R T
  have hy : ∑ i, j (w i) * gen R Y i = 0 := by
    apply (show Injective T.val from Subtype.val_injective)
    rw [map_sum,map_zero]
    have hh := congrArg form he
    rw [map_sum,map_zero] at hh
    refine Eq.trans (sum_congr rfl ?_) hh
    intro i _
    rw [map_smul,MvPolynomial.smul_eq_C_mul]
    rfl
  have hx : ∑ i, j (w i) * relation Y a i ∈ B := by
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
  change ∑ i, j (w i) * (gen R Y i - j (a i)) ∈ B at hx
  simp only [mul_sub,Finset.sum_sub_distrib,hy,zero_sub,neg_mem_iff] at hx
  apply hq
  rw [map_sum]
  simp_rw [map_mul]
  exact hx

variable [IsNoetherianRing R]

theorem linear_budget (A : Matrix I J R) (f : R →+* K) (hf : Injective f)
    (U : H → I → R) (a : H → R) (hc : ∀ j, ∃ h, U h = A.col j)
    (m : Ideal R) [m.IsPrime] (ha : ∀ h, a h ∈ m) {d : ℕ}
    (hd : ∀ q : Ideal R, q.IsPrime → q ≤ m →
      (∀ w : H → R, ∑ i, w i • U i = 0 → ∑ i, w i * a i ∈ q) → d ≤ q.height) :
    (A.map f).rank + d ≤ Fintype.card H := by
  let Y := fun i => form (U i)
  let T := generated R Y
  have : Algebra.FiniteType R T := Algebra.FiniteType.adjoin_of_finite (Set.finite_range Y)
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing R _
  have hu (j) : form (A.col j) ∈ T := by
    obtain ⟨i,hi⟩ := hc j
    rw [← hi]
    exact (gen R Y i).property
  refine bound (eps T) (algebraMap R T) (eps_left T) m (rank_le A f hf T hu)
    (relation Y a) ?_ (generated_surject Y a) ?_
  · intro i
    change eps T (gen R Y i - algebraMap R T (a i)) ∈ m
    rw [map_sub,eps_left T]
    change MvPolynomial.eval 0 (form (U i)) - a i ∈ m
    rw [eval_zero,zero_sub]
    exact m.neg_mem (ha _)
  · intro q hq hle he
    exact hd q hq hle (linear_relations U a q he)


open Matrix

/-- A row-functional rank bound, with any finite number of simultaneous
right-hand sides. This is the order ideal estimate needed for tilings.
The proof uses the ordinary Krull height theorem. -/
theorem rank_bound (A : Matrix I J R) (f : R →+* K) (hf : Injective f)
    (e : H → I → R) (ℓ : (I → R) →ₗ[R] R) (m : Ideal R) [m.IsPrime]
    (ha : ∀ j, ℓ (A.col j) ∈ m) (he : ∀ h, ℓ (e h) ∉ m) {d : ℕ}
    (hd : ∀ q : Ideal R, q.IsPrime → q ≤ m →
      (∀ h b v, A *ᵥ v = b • e h → b ∈ q) → d ≤ q.height) :
    (A.map f).rank + d ≤ Fintype.card J + Fintype.card H := by
  classical
  let U : J ⊕ H → I → R := Sum.elim A.col e
  let a : J ⊕ H → R := Sum.elim (fun j => ℓ (A.col j)) 0
  rw [← Fintype.card_sum]
  apply linear_budget A f hf U a (fun j => ⟨.inl j,rfl⟩) m
  · rintro (j|h)
    · exact ha j
    · exact m.zero_mem
  intro q hq hle hrel
  apply hd _ hq hle
  intro h b v hv
  let w : J ⊕ H → R := Sum.elim v (Pi.single h (-b))
  have hmul : ∑ j, v j • A.col j = b • e h := by
    rw [← hv]
    ext i
    simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
  have hz : ∑ i, w i • U i = 0 := by
    rw [Fintype.sum_sum_type]
    simp [w,U,Pi.single_apply,hmul]
  have hr := hrel w hz
  have ht : b * ℓ (e h) ∈ q := by
    have hh := congrArg ℓ hmul
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    simpa [w,a,Fintype.sum_sum_type,hh] using hr
  exact (hq.mem_or_mem ht).resolve_right (fun ht => he h (hle ht))

end Hepta.Height
