module

public import Poly.CommonBasic

@[expose] public section

/-! The common-centre obstruction. We count a point with its multiplicities
under all `2n` symmetries, so no freeness assumption on its orbit is needed. -/

noncomputable section
namespace Poly
open Set Hepta Complex
open scoped ComplexConjugate

namespace Dissection
variable {n k : ℕ} (D : Dissection n k)

/-- A finite set of isometries preserving the frame and permuted by each change
of placement gives a divisibility obstruction. Arbitrary common edges are
allowed, since the point counted below avoids all their inverse images. -/
theorem dvd_card_motions {ι : Type*} [Fintype ι] (G : ι → Iso) (o : Fin k)
    (hG : ∀ a, G a '' frame n 1 = frame n 1)
    (hp : ∀ i, ∃ e : ι ≃ ι, ∀ a, G (e a) = (G a).trans (D.rel o i)) :
    k ∣ Fintype.card ι := by
  classical
  let U := fun t : ι × Fin k => (G t.1) ⁻¹' (frontier (D.part t.2))ᶜ
  have hopen (t) : IsOpen (U t) := isClosed_frontier.isOpen_compl.preimage (G t.1).continuous
  have hdense (t) : Dense (U t) := by
    apply Dense.preimage _ (G t.1).toHomeomorph.isOpenMap
    exact interior_eq_empty_iff_dense_compl.mp (interior_frontier (D.region t.2).closed)
  obtain ⟨z, hz, hclear⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty _
    isOpen_interior (D.part_thick o)
  have inz (a : ι) : G a z ∈ frame n 1 := by
    have hf := mem_image_of_mem (G a) (D.sub o (interior_subset hz))
    rwa [hG] at hf
  have inside (a : ι) (i : Fin k) (hi : G a z ∈ D.part i) :
      G a z ∈ interior (D.part i) := by
    by_contra hout
    exact mem_iInter.mp hclear (a, i) ⟨subset_closure hi, hout⟩
  let hits := fun (a : ι) (i : Fin k) => if G a z ∈ D.part i then 1 else (0 : ℕ)
  have one (a : ι) : ∑ i : Fin k, hits a i = 1 := by
    obtain ⟨i, hi⟩ := D.covered (inz a)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact ite_eq_left hi
    · intro j _ hji
      exact ite_eq_right fun hj => disjoint_left.mp (D.apart hji) (inside a j hj) (inside a i hi)
  have same (i : Fin k) : ∑ a : ι, hits a i = ∑ a : ι, hits a o := by
    obtain ⟨e, he⟩ := hp i
    symm
    apply Fintype.sum_equiv e
    intro a
    have ht : G (e a) z ∈ D.part i ↔ G a z ∈ D.part o := by
      rw [he, IsometryEquiv.trans_apply, ← D.rel_part o i]
      exact (D.rel o i).injective.mem_set_image
    simp only [hits, ht]
  refine ⟨∑ a : ι, hits a o, ?_⟩
  calc
    Fintype.card ι = ∑ a : ι, ∑ i : Fin k, hits a i := by simp_rw [one]; simp
    _ = ∑ i : Fin k, ∑ a : ι, hits a i := Finset.sum_comm
    _ = k * ∑ a : ι, hits a o := by simp_rw [same]; simp

end Dissection

namespace Common
variable {n : ℕ}

/-- Rotation by a power of the primitive root after optional conjugation. -/
def sym (n : ℕ) (a : Bool × Fin n) : Iso :=
  let u : Circle := ⟨root n ^ a.2.val, by
    change root n ^ a.2.val ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    simp [root]⟩
  if a.1 then conjLIE.toIsometryEquiv.trans (rotation u).toIsometryEquiv
  else (rotation u).toIsometryEquiv

theorem sym_apply (a : Bool × Fin n) (z : ℂ) :
    sym n a z = root n ^ a.2.val * (if a.1 then conj z else z) := by
  unfold sym
  split <;> rfl

theorem sym_zero (a : Bool × Fin n) : sym n a 0 = 0 := by simp [sym_apply]
theorem sym_one (a : Bool × Fin n) : sym n a 1 ∈ crown n 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.2.isLt
  simp [sym_apply, crown, root_pow_n hn]

theorem sym_injective (hn : 0 < n) : Function.Injective (sym n) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ he
  have hu := congrArg (fun g : Iso => g 1) he
  have hv := congrArg (fun g : Iso => g I) he
  simp [sym_apply] at hu
  have hij : i = j := Fin.ext ((root_primitive hn).pow_inj i.isLt j.isLt hu)
  subst j
  have hp : root n ^ i.val ≠ 0 := pow_ne_zero _ ((root_primitive hn).ne_zero hn.ne')
  have hb : b = c := by
    simp only [sym_apply] at hv
    have h := mul_left_cancel₀ hp hv
    have him := congrArg Complex.im h
    cases b <;> cases c <;> first | rfl | norm_num at him
  rw [hb]

theorem sym_perm (hn : 0 < n) (g : Iso) (h0 : g 0 = 0)
    (hg : g '' frame n 1 = frame n 1) :
    ∃ e : (Bool × Fin n) ≃ (Bool × Fin n), ∀ a, sym n (e a) = (sym n a).trans g := by
  have aux (a : Bool × Fin n) : ∃ c, sym n c = (sym n a).trans g := by
    have hmem := mem_image_of_mem g (subset_convexHull ℝ _ (sym_one a))
    change g (sym n a 1) ∈ g '' frame n 1 at hmem
    rw [hg] at hmem
    have hnorm : ‖g (sym n a 1)‖ = 1 := by
      rw [← dist_zero_right, ← h0, g.dist_eq, dist_zero_right]
      exact crown_unit hn norm_one (sym_one a)
    obtain ⟨u, b, hu, he⟩ := crown_form hn ((sym n a).trans g)
      (by simp only [IsometryEquiv.trans_apply, sym_zero, h0])
      (show (1 : ℂ) ∈ crown n 1 from rfl) (unit_crown hn hmem hnorm)
    let : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi, hiu⟩ := (root_primitive hn).eq_pow_of_pow_eq_one
      (show (u : ℂ)^n = 1 from Eq.trans hu (one_pow n))
    refine ⟨(b, ⟨i, hi⟩), IsometryEquiv.ext fun z => ?_⟩
    rw [sym_apply, he]
    simp only [hiu]
  choose f hf using aux
  have hi : Function.Injective f := by
    intro a b h
    have he := congrArg (sym n) h
    rw [hf, hf] at he
    exact sym_injective hn (IsometryEquiv.ext fun z => g.injective
      (congrArg (fun h : Iso => h z) he))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, rfl⟩), hf⟩

end Common

namespace Dissection
open Common
variable {n k : ℕ} (D : Dissection n k)

/-- If the same prototype point goes to the centre in every placement, every
relative motion is a symmetry and the number of pieces divides `2*n`. -/
theorem center_dvd (hn : 0 < n) {x : ℂ} (h : ∀ i, D.f i x = 0) : k ∣ 2 * n := by
  obtain ⟨o, ho⟩ := D.covered (subset_convexHull ℝ _ (show (1 : ℂ) ∈ crown n 1 from rfl))
  have hs (a : Bool × Fin n) : sym n a '' frame n 1 = frame n 1 :=
    crown_motion hn _ (sym_zero a) (show (1 : ℂ) ∈ crown n 1 from rfl) (sym_one a)
  suffices k ∣ Fintype.card (Bool × Fin n) by simpa using this
  apply D.dvd_card_motions (sym n) o hs
  intro i
  have h0 : D.rel o i 0 = 0 := by
    rw [← h o, rel, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply, h i, h o]
  have hit := mem_image_of_mem (D.rel o i) ho
  rw [D.rel_part] at hit
  have hn1 : ‖D.rel o i 1‖ = 1 := by
    rw [← dist_zero_right, ← h0, IsometryEquiv.dist_eq, dist_zero_right, norm_one]
  apply sym_perm hn (D.rel o i) h0
  exact crown_motion hn _ h0 (show (1 : ℂ) ∈ crown n 1 from rfl) (unit_crown hn (D.sub i hit) hn1)

end Dissection
end Poly
