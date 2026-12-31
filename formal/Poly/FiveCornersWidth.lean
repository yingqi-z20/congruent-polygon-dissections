module

public import Poly.FiveCornersNormal
public import Poly.OrbitMotion

@[expose] public section

/-! The scaled-width parameter of the six-point test is strictly less
than two. The only disjointness assumption concerns the first three
placements. No finite search or interval certificate enters here. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n : ℕ} {Q E : Set ℂ} {u : ℂ} {t : ℝ} {e : Bool}

/-- Congruent dihedral copies covering a neighbourhood of every vertex
with disjoint interiors have multiplicity dividing 2n. E is the closed
exceptional set on which we do not ask that these copies cover. -/
theorem local_dvd {ι : Type*} [Fintype ι] (hn : 3 ≤ n)
    (g : ι → Iso) (A : ι → Set ℂ) (hA : ∀ i, g i '' Q = A i)
    (h0 : ∀ i, g i 0 = 0) (hg : ∀ i, g i '' frame n 1 = frame n 1)
    (hQ : IsClosed Q) (hE : IsClosed E) (hmiss : ∀ v ∈ crown n 1, v ∉ E)
    (hcv : ∀ z ∈ frame n 1, z ∉ E → ∃ i, z ∈ A i)
    (hap : Pairwise fun i j => Disjoint (interior (A i)) (interior (A j))) :
    Fintype.card ι ∣ 2*n := by
  classical
  have hp : 0 < n := by omega
  let V := ⋂ a : Bool × Fin n, sym n a ⁻¹' Eᶜ
  have hv : IsOpen V := isOpen_iInter_of_finite fun a =>
    hE.isOpen_compl.preimage (sym n a).continuous
  have hv₁ : (1:ℂ) ∈ V := mem_iInter.mpr fun a => hmiss _ (sym_one a)
  have h₁ : (1:ℂ) ∈ closure (interior (frame n 1)) := by
    let i : Fin n := ⟨0,hp⟩
    have hi := (sector_cell hn i).thick.mono (interior_mono (sec_sub_frame hn i))
    rw [frame,(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  let U := fun a : Bool × Fin n => sym n a ⁻¹' (frontier Q)ᶜ
  have hopen (a) : IsOpen (U a) := isClosed_frontier.isOpen_compl.preimage (sym n a).continuous
  have hdense (a) : Dense (U a) := by
    apply Dense.preimage _ (sym n a).toHomeomorph.isOpenMap
    exact interior_eq_empty_iff_dense_compl.mp (interior_frontier hQ)
  obtain ⟨z,⟨hz,hz'⟩,hclear⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty _
    (hv.inter isOpen_interior) (mem_closure_iff.mp h₁ _ hv hv₁)
  have inside (a : Bool × Fin n) (ha : sym n a z ∈ Q) : sym n a z ∈ interior Q := by
    by_contra hout
    exact mem_iInter.mp hclear a ⟨subset_closure ha,hout⟩
  choose f hf using fun i => sym_perm hp (g i) (h0 i) (hg i)
  have hm (i : ι) (a : Bool × Fin n) : sym n a z ∈ A i ↔ sym n ((f i).symm a) z ∈ Q := by
    have he := hf i ((f i).symm a)
    rw [Equiv.apply_symm_apply] at he
    rw [← hA,he,IsometryEquiv.trans_apply,(g i).injective.mem_set_image]
  have hi (i : ι) (a : Bool × Fin n) (h : sym n a z ∈ A i) :
      sym n a z ∈ interior (A i) := by
    have he := hf i ((f i).symm a)
    rw [Equiv.apply_symm_apply] at he
    rw [← hA,← iso_int,he,IsometryEquiv.trans_apply]
    exact mem_image_of_mem _ (inside _ ((hm i a).mp h))
  let hit := fun a : Bool × Fin n => if sym n a z ∈ Q then 1 else (0:ℕ)
  have hone (a : Bool × Fin n) : (∑ i, hit ((f i).symm a)) = 1 := by
    have h := mem_image_of_mem (sym n a) (interior_subset hz')
    rw [sym_frame hp] at h
    obtain ⟨i,hiz⟩ := hcv _ h (mem_iInter.mp hz a)
    rw [Fintype.sum_eq_single i]
    · exact ite_eq_left ((hm i a).mp hiz)
    · intro j hji
      exact ite_eq_right fun hj => disjoint_left.mp (hap hji)
        (hi j a ((hm j a).mpr hj)) (hi i a hiz)
  refine ⟨∑ a, hit a, ?_⟩
  calc
    2*n = ∑ a : Bool × Fin n, ∑ i, hit ((f i).symm a) := by simp [hone]
    _ = ∑ i, ∑ a : Bool × Fin n, hit ((f i).symm a) := Finset.sum_comm
    _ = Fintype.card ι * ∑ a, hit a := by simp [Equiv.sum_comp]

/-- The first three positions all come from symmetries of the mother. -/
def principal (u : ℂ) (Q : Set ℂ) : Fin 3 → Set ℂ :=
  ![Q,(u * ·) '' Q,Hepta.flip ((u * ·) '' Q)]

def lastTwo (t : ℝ) (e : Bool) (Q : Set ℂ) : Set ℂ :=
  spin t 2 '' Q ∪ (if e then Hepta.flip (spin t 1 '' Q) else spin t 1 '' Q)

theorem last_contact (hn : 3 ≤ n) (hcop : Nat.Coprime n 6) (hu : u ∈ crown n 1)
    (hQ : IsClosed Q) (hcv : remaining t e u Q = frame n 1)
    (hap : Pairwise fun i j =>
      Disjoint (interior (principal u Q i)) (interior (principal u Q j))) :
    ∃ v ∈ crown n 1, v ∈ lastTwo t e Q := by
  have hp : 0 < n := by omega
  have hQ' : IsCompact Q := ((crown_finite hp).isCompact_convexHull ℝ).of_isClosed_subset
    hQ (fun _ hz => (first_two hcv hz).1)
  have hE : IsClosed (lastTwo t e Q) := by
    have hc (k) := hQ'.image (show Continuous (spin t k) by unfold spin; fun_prop)
    apply IsClosed.union (hc 2).isClosed
    cases e
    · exact (hc 1).isClosed
    · exact ((hc 1).image (show Continuous (conj : ℂ → ℂ) from continuous_conj)).isClosed
  let r : Circle := ⟨u,by
    change u ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,crown_unit hp norm_one hu]⟩
  let R := (rotation r).toIsometryEquiv
  let J := conjLIE.toIsometryEquiv
  let g : Fin 3 → Iso := ![IsometryEquiv.refl ℂ,R,R.trans J]
  have hA (i) : g i '' Q = principal u Q i := by
    fin_cases i
    · exact image_id Q
    · rfl
    · exact (image_image J R Q).symm
  have h0 (i) : g i 0 = 0 := by
    fin_cases i
    · rfl
    · simp [g,R]
    · simp [g,R,J]
  have hg (i) : g i '' frame n 1 = frame n 1 := by
    apply crown_motion hp _ (h0 i) (show (1:ℂ) ∈ crown n 1 from rfl)
    fin_cases i
    · rfl
    · change u*1 ∈ crown n 1
      rwa [mul_one]
    · change (conj (u*1))^n = 1^n
      rw [mul_one,← map_pow,show u^n = 1^n from hu,one_pow,map_one]
  have hcx (z) (hz : z ∈ frame n 1) (hz' : z ∉ lastTwo t e Q) : ∃ i, z ∈ principal u Q i := by
    rw [← hcv] at hz
    rcases hz with (((hz|hz)|hz)|hz)|hz
    · exact ⟨0,hz⟩
    · exact ⟨1,hz⟩
    · exact ⟨2,hz⟩
    · exact False.elim (hz' (.inl hz))
    · exact False.elim (hz' (.inr hz))
  by_contra! hmiss
  have hd : 3 ∣ 2*n := local_dvd hn g _ hA h0 hg hQ hE hmiss hcx hap
  have hd' := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) hd
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hd' (by decide) hcop

/-- The signed choice of the centre is immaterial. After the prescribed
half turn, the scale in the proof is (1 − cos (π/n)) / |t|. -/
theorem width_bound (hn : 3 ≤ n) (hcop : Nat.Coprime n 6) (hu : u ∈ crown n 1)
    (ht : t ≠ 0) (hQ : IsClosed Q) (hcv : remaining t e u Q = frame n 1)
    (hap : Pairwise fun i j =>
      Disjoint (interior (principal u Q i)) (interior (principal u Q j))) :
    (1 - Real.cos (alpha n)) / |t| < 2 := by
  apply (div_lt_iff₀ (abs_pos.mpr ht)).mpr
  have aux {v : ℂ} {j : ℤ} (hj : j = 1 ∨ j = 2)
      (hv : v ∈ crown n 1) (hz : v ∈ spin t j '' Q) :
      1 - Real.cos (alpha n) < 2*|t| := by
    apply width_of_contact hn hcop hj hv
    obtain ⟨x,hx,rfl⟩ := hz
    rw [spin_add,neg_add_cancel,spin_zero]
    exact (first_two hcv hx).1
  obtain ⟨v,hv,hz⟩ := last_contact hn hcop hu hQ hcv hap
  rcases hz with hz|hz
  · exact aux (.inr rfl) hv hz
  cases e
  · exact aux (.inl rfl) hv hz
  · obtain ⟨x,hx,rfl⟩ := hz
    apply aux (.inl rfl) _ hx
    change (conj x)^n = 1^n at hv
    have h := congrArg (conj : ℂ → ℂ) hv
    change x^n = 1^n
    simpa only [← map_pow,conj_conj,one_pow,map_one] using h

end Poly.FiveCorners
