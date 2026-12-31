module

public import Poly.SignedFlowCells

@[expose] public section

/-! Counting the affine comparisons needed for a mask or a label.
Only their number matters. Arbitrary choices on the finite set of
realized codes are allowed. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Complex Winding Hepta
open scoped Classical ComplexConjugate

def Cost {α : Type*} (B : ℕ) (f : ℂ → α) : Prop :=
  ∃ F : Finset Test, F.card ≤ B ∧ ∀ x y, code F x = code F y → f x = f y

variable {α β : Type*} {f : ℂ → α} {g : ℂ → β} {A B : ℕ} {K : Set ℂ}

theorem Cost.const (a : α) : Cost 0 (fun _ => a) := ⟨∅,by simp,fun _ _ _ => rfl⟩

theorem Cost.mono (h : Cost A f) (hab : A ≤ B) : Cost B f := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF.trans hab,h⟩

theorem Cost.derive (h : Cost A f) (he : ∀ x y, f x = f y → g x = g y) : Cost A g := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF,fun x y e => he x y (h x y e)⟩

theorem Cost.pair (h : Cost A f) (h' : Cost B g) : Cost (A+B) (fun z => (f z,g z)) := by
  obtain ⟨F,hF,h⟩ := h
  obtain ⟨G,hG,h'⟩ := h'
  refine ⟨F ∪ G,(Finset.card_union_le ..).trans (Nat.add_le_add hF hG),fun x y e => ?_⟩
  refine Prod.ext (h _ _ (code_eq_iff.mpr ?_)) (h' _ _ (code_eq_iff.mpr ?_))
  · exact fun t ht => code_eq_iff.mp e _ (Finset.mem_union_left _ ht)
  · exact fun t ht => code_eq_iff.mp e _ (Finset.mem_union_right _ ht)

theorem Cost.family {ι : Type*} [Fintype ι] {f : ι → ℂ → α} (h : ∀ i, Cost A (f i)) :
    Cost (Fintype.card ι * A) (fun z i => f i z) := by
  unfold Cost at h
  choose F hF he using h
  refine ⟨Finset.univ.biUnion F,Finset.card_biUnion_le.trans ?_,fun x y e => funext fun i => ?_⟩
  · simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (F i).card) A (fun i _ => hF i)
  · exact he i x y (code_eq_iff.mpr (fun t ht => code_eq_iff.mp e _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩)))

private def pull (r u : ℂ) (t : Test) : Test := (conj r*t.1,eval t u)

private theorem pull_eval (r u z : ℂ) (t : Test) : eval (pull r u t) z = eval t (r*z+u) := by
  simp only [pull,eval,det,conj_re,conj_im,mul_re,mul_im,add_re,add_im]
  ring

theorem Cost.pre (h : Cost A f) (r u : ℂ) : Cost A (fun z => f (r*z+u)) := by
  obtain ⟨F,hF,h⟩ := h
  refine ⟨F.image (pull r u),Finset.card_image_le.trans hF,fun x y e => h _ _ (code_eq_iff.mpr ?_)⟩
  intro t ht
  simpa only [pull_eval] using code_eq_iff.mp e _ (Finset.mem_image_of_mem (pull r u) ht)

theorem Cost.shift (h : Cost A f) (u : ℂ) : Cost A (fun z => f (z+u)) := by
  simpa only [one_mul] using h.pre 1 u

theorem cost_single (t : Test) : Cost 1 (fun z => 0 ≤ eval t z) :=
  ⟨{t},by simp,fun _ _ e => propext (code_eq_iff.mp e _ (Finset.mem_singleton_self t))⟩

theorem cost_edge (a b : ℂ) : Cost 1 (fun z => 0 ≤ det (b-a) (z-a)) := by
  simpa only [eval,add_zero,sub_eq_add_neg] using (cost_single (b-a,0)).shift (-a)

abbrev Tests (B : ℕ) (K : Set ℂ) := Cost B (fun z => z ∈ K)

theorem cost_tri {a b c : ℂ} (hp : 0 < det (b-a) (c-a)) : Tests 3 (tri a b c) := by
  apply ((cost_edge a b).pair ((cost_edge b c).pair (cost_edge c a))).derive
  intro x y e
  simp only [Prod.mk.injEq] at e
  exact propext (by rw [mem_tri hp,mem_tri hp,e.1,e.2.1,e.2.2])

theorem cost_frame {n : ℕ} {s : ℂ} (hn : 3 ≤ n) (hs : s ≠ 0) : Tests (n*3) (frame n s) := by
  let T := fun i : Fin n => tri 0 (s*root n^i.val) (s*root n^(i.val+1))
  have h : Cost (n*3) (fun z i => z ∈ T i) := by
    simpa only [Fintype.card_fin] using Cost.family (f := fun i z => z ∈ T i) (fun i => cost_tri (fan_pos_zero hn hs i))
  apply h.derive
  intro x y e
  rw [← (frame_fan hn hs).cover]
  apply propext
  rw [mem_iUnion,mem_iUnion]
  exact exists_congr (fun i => iff_of_eq (congrFun e i))

/-- A degenerate triangle can be discarded on the same finite-line convention. -/
theorem test_tri (a b c : ℂ) : ∃ K : Set ℂ, K ⊆ tri a b c ∧ Tests 3 K ∧
    Off (fun z => chi K z = chi (tri a b c) z) := by
  rcases lt_trichotomy 0 (det (b-a) (c-a)) with hp|hp|hp
  · exact ⟨_,Subset.rfl,cost_tri hp,Off.of_all fun _ => rfl⟩
  · refine ⟨∅,empty_subset _,(Cost.const False).mono (by decide),?_⟩
    have hn : ∃ d : ℂ, d ≠ 0 ∧ det d (b-a) = 0 ∧ det d (c-a) = 0 := by
      by_cases h : b-a = 0
      · by_cases h' : c-a = 0
        · exact ⟨1,one_ne_zero,by simp [h,det],by simp [h',det]⟩
        · exact ⟨c-a,h',by simp [h,det],by unfold det; ring⟩
      · exact ⟨b-a,h,by unfold det; ring,hp.symm⟩
    obtain ⟨d,hd,hb,hc⟩ := hn
    have hs : tri a b c ⊆ {z | det d (z-a) = 0} := by
      apply convexHull_min
      · rintro _ (rfl|rfl|rfl)
        · simp [det]
        · exact hb
        · exact hc
      · intro x hx y hy r s _ _ he
        change det d (x-a) = 0 at hx
        change det d (y-a) = 0 at hy
        change det d _ = 0
        simp only [det,sub_im,sub_re,add_re,add_im,smul_im,smul_re,smul_eq_mul] at *
        linear_combination r * hx + s * hy + (d.re*a.im-d.im*a.re) * he
    exact (Off.line a hd).mono fun z hz => by
      have hn : z ∉ tri a b c := fun h => hz (hs h)
      simp [chi,hn]
  · have h : tri a b c = tri a c b := by
      unfold tri
      congr 1
      ext
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    rw [h]
    exact ⟨_,Subset.rfl,cost_tri (by rw [det_swap]; exact neg_pos.mpr hp),Off.of_all fun _ => rfl⟩

/-- A single bounded-complexity convex piece may include only some of its faces. -/
def Patch (B : ℕ) (K : Set ℂ) : Prop := Convex ℝ K ∧ Tests B K

theorem Patch.pre (h : Patch B K) (r u : ℂ) : Patch B {z | r*z+u ∈ K} := by
  refine ⟨?_,h.2.pre r u⟩
  intro x hx y hy a b ha hb he
  change r*(a • x + b • y)+u ∈ K
  have e : r*(a • x + b • y)+u = a • (r*x+u) + b • (r*y+u) := by
    have e' : (a:ℂ)+b=1 := by exact_mod_cast he
    simp only [real_smul]
    linear_combination -u*e'
  rw [e]
  exact h.1 hx hy ha hb he

theorem Patch.shift (h : Patch B K) (u : ℂ) : Patch B {z | z-u ∈ K} := by
  simpa only [one_mul,sub_eq_add_neg] using h.pre 1 (-u)

theorem patch_cell {F : Finset Test} (h : F.card ≤ A) (C : Finset Test) :
    Patch A {z | code F z = C} :=
  ⟨convex_cell F C,F,h,fun _ _ e => congrArg (· = C) e⟩

end Poly.Signed.Flow
