module
public import Hepta.RankBound

@[expose] public section
noncomputable section
namespace Hepta.Height
open Function Finset Module Matrix

variable {R K I J H : Type*} [CommRing R] [Field K] [Fintype I] [Fintype J]

omit [Fintype J] in
theorem lift_form (f : R →+* K) (hf : Surjective f) (u : (I → K) →ₗ[K] K) :
    ∃ g : (I → R) →ₗ[R] R, ∀ x, f (g x) = u (f ∘ x) := by
  classical
  choose a ha using (fun i : I => hf (u (Pi.single i 1)))
  let g : (I → R) →ₗ[R] R := ∑ i, (a i) • LinearMap.proj i
  refine ⟨g, fun x => ?_⟩
  have he : (f ∘ x) = ∑ i, f (x i) • (Pi.single i 1 : I → K) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  simp [g,LinearMap.sum_apply,ha,mul_comm]

omit [Fintype J] in
theorem clear_pivots (A : Matrix I J R) (f : R →+* K) (hf : Surjective f)
    {r : ℕ} (e : Fin r → J) (θ : (I → K) →ₗ[K] (Fin r → K))
    (hθ : ∀ i, θ ((A.map f).col (e i)) = Pi.single i 1)
    (s : Finset (Fin r)) (ℓ : (I → R) →ₗ[R] R)
    (hℓ : ∀ i ∈ s, f (ℓ (A.col (e i))) = 0) :
    ∃ g : (I → R) →ₗ[R] R, (∀ i ∈ s, g (A.col (e i)) = 0) ∧ ∀ x, f (g x) = f (ℓ x) := by
  classical
  induction s using Finset.induction_on generalizing ℓ with
  | empty => exact ⟨ℓ,by simp,fun _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩ := lift_form f hf ((LinearMap.proj i).comp θ)
    have ht (j) : f (u (A.col (e j))) = if i = j then 1 else 0 := by
      rw [hu,LinearMap.comp_apply,LinearMap.proj_apply]
      change θ ((A.map f).col (e j)) i = _
      rw [hθ,Pi.single_apply]
    obtain ⟨v,hv,hv'⟩ := ih u (by
      intro j hj
      rw [ht,ite_eq_right (by rintro rfl; contradiction)])
    obtain ⟨w,hw,hw'⟩ := ih ℓ (fun j hj => hℓ j (mem_insert_of_mem hj))
    let x := A.col (e i)
    have hx : f (w x) = 0 := (hw' x).trans (hℓ i (mem_insert_self ..))
    have hy : f (v x) = 1 := by rw [hv',ht,ite_eq_left rfl]
    refine ⟨(v x) • w - (w x) • v,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp [x,mul_comm]
      · simp [hw _ hj,hv _ hj]
    · intro z
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,map_sub,map_mul,hy,hx,
        hw',one_mul,zero_mul,sub_zero]

theorem pivots (A : Matrix I J R) (f : R →+* K) (hf : Surjective f)
    (ℓ : (I → R) →ₗ[R] R) (hℓ : ∀ j, f (ℓ (A.col j)) = 0) :
    ∃ (s : Finset J) (g : (I → R) →ₗ[R] R),
      s.card = (A.map f).rank ∧ (∀ j ∈ s, g (A.col j) = 0) ∧ ∀ x, f (g x) = f (ℓ x) := by
  classical
  obtain ⟨e,θ,hθ⟩ := duals (A.map f)
  have hi : Injective e := by
    intro i j he
    have h := congrFun (hθ i) i
    by_contra hn
    rw [he,hθ,Pi.single_eq_of_ne hn,Pi.single_eq_same] at h
    exact zero_ne_one h
  obtain ⟨g,hg,hg'⟩ := clear_pivots A f hf e θ hθ univ ℓ (fun _ _ => hℓ _)
  refine ⟨univ.image e,g,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],?_,hg'⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact hg i hi


/-- In the residue field all right-hand sides can use the same cleared
row. This saves one generator per right-hand side. -/
theorem residue_bound [IsNoetherianRing R] (A : Matrix I J R)
    (f : R →+* K) (hf : Surjective f) (e : H → I → R) (ℓ : (I → R) →ₗ[R] R)
    (ha : ∀ j, f (ℓ (A.col j)) = 0) (he : ∀ h, f (ℓ (e h)) ≠ 0) {d : ℕ}
    (hd : ∀ q : Ideal R, q.IsPrime → q ≤ RingHom.ker f →
      (∀ h b v, A *ᵥ v = b • e h → b ∈ q) → d ≤ q.height) :
    (A.map f).rank + d ≤ Fintype.card J := by
  classical
  obtain ⟨s,g,hs,hg,hg'⟩ := pivots A f hf ℓ ha
  let t := sᶜ.image (fun j => g (A.col j))
  have hle : Ideal.span (t:Set R) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (hg' _).trans (ha j)
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q,hq,hqm⟩ := Ideal.exists_minimalPrimes_le hle
  have hh : (d:ℕ∞) ≤ q.height := by
    apply hd q hq.1.1 hqm
    intro h b v hv
    have hu : ∑ j, v j • A.col j = b • e h := by
      rw [← hv]
      ext i
      simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
    have hm := congrArg g hu
    rw [map_sum,map_smul,smul_eq_mul] at hm
    have hprod : b * g (e h) ∈ q := by
      rw [← hm]
      apply Ideal.sum_mem
      intro j _
      rw [map_smul,smul_eq_mul]
      apply Ideal.mul_mem_left
      by_cases hj : j ∈ s
      · rw [hg j hj]
        exact q.zero_mem
      · exact hq.1.2 (Ideal.subset_span (mem_image_of_mem _ (mem_compl.mpr hj)))
    exact (hq.1.1.mem_or_mem hprod).resolve_right (fun hx => he h ((hg' _).symm.trans (hqm hx)))
  have hu : d ≤ t.card := by
    exact_mod_cast hh.trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq)
  rw [← hs]
  exact (add_le_add_right (hu.trans card_image_le) _).trans_eq (card_add_card_compl s)

end Hepta.Height
