module

public import Poly.Signed

@[expose] public section

/-! The planar affine tests in §4 of families/有符号分割.md.
Cutting a convex sign cell in two forces it to meet the new line.
In a line the new cut has at most one point. This gives a quadratic
bound, including all boundary decisions and redundant tests. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Complex Winding
open scoped Classical

abbrev Test := ℂ × ℝ

def eval (t : Test) (z : ℂ) : ℝ := det t.1 z + t.2

def code (F : Finset Test) (z : ℂ) : Finset Test := F.filter fun t => 0 ≤ eval t z

def cells (F : Finset Test) (X : Set ℂ) : Finset (Finset Test) :=
  F.powerset.filter fun C => ∃ z ∈ X, code F z = C

theorem mem_cells {F : Finset Test} {X : Set ℂ} {C : Finset Test} :
    C ∈ cells F X ↔ ∃ z ∈ X, code F z = C := by
  rw [cells,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨z,_,rfl⟩
  exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)

theorem code_eq_iff {F : Finset Test} {z w : ℂ} : code F z = code F w ↔
    ∀ t ∈ F, (0 ≤ eval t z ↔ 0 ≤ eval t w) := by
  constructor
  · intro h t ht
    simpa only [code,Finset.mem_filter,ht,true_and] using Finset.ext_iff.mp h t
  · intro h
    ext t
    by_cases ht : t ∈ F
    · simp [code,ht,h _ ht]
    · simp [code,ht]

theorem eval_affine (t : Test) (x y : ℂ) {a b : ℝ} (he : a+b=1) :
    eval t (a • x + b • y) = a*eval t x + b*eval t y := by
  simp only [eval,det,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  linear_combination -t.2 * he

theorem convex_cell (F C : Finset Test) : Convex ℝ {x | code F x = C} := by
  intro x hx y hy a b ha hb he
  change code F x = C at hx
  change code F y = C at hy
  change code F _ = C
  rw [← hx,code_eq_iff]
  intro t ht
  have h := code_eq_iff.mp (hx.trans hy.symm) t ht
  rw [eval_affine _ _ _ he]
  by_cases h₁ : 0 ≤ eval t x
  · exact iff_of_true (add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb (h.mp h₁))) h₁
  have h₂ := mt h.mpr h₁
  have hx' := lt_of_not_ge h₁
  have hy' := lt_of_not_ge h₂
  refine iff_of_false (not_le_of_gt ?_) h₁
  rcases ha.eq_or_lt with h'|h'
  · subst a
    simpa [show b = 1 by linarith] using hy'
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h' hx') (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)

private theorem cut (F : Finset Test) (t : Test) (X : Set ℂ) (hX : Convex ℝ X)
    {B : ℕ} (hB : ∀ x ∈ X, ∀ y ∈ X, eval t x < 0 → 0 ≤ eval t y →
        (cells F (X ∩ {z | eval t z = 0})).card ≤ B) :
    (cells (insert t F) X).card ≤ (cells F X).card + B := by
  let A := cells F (X ∩ {z | eval t z < 0})
  let D := cells F (X ∩ {z | 0 ≤ eval t z})
  have h₁ : cells (insert t F) X ⊆ A ∪ D.image (insert t) := by
    intro C hc
    obtain ⟨x,hx,rfl⟩ := mem_cells.mp hc
    rw [code,Finset.filter_insert]
    split
    next h => exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨code F x,mem_cells.mpr ⟨x,⟨hx,h⟩,rfl⟩,rfl⟩)
    next h => exact Finset.mem_union_left _ (mem_cells.mpr ⟨x,⟨hx,lt_of_not_ge h⟩,rfl⟩)
  have h₂ : A ∪ D ⊆ cells F X := by
    intro C hc
    rcases Finset.mem_union.mp hc with h|h <;>
      obtain ⟨x,hx,rfl⟩ := mem_cells.mp h <;> exact mem_cells.mpr ⟨x,hx.1,rfl⟩
  have h₃ : (A ∩ D).card ≤ B := by
    by_cases h : (A ∩ D).Nonempty
    · obtain ⟨C,hc⟩ := h
      obtain ⟨h₄,h₅⟩ := Finset.mem_inter.mp hc
      obtain ⟨x,hx,_⟩ := mem_cells.mp h₄
      obtain ⟨y,hy,_⟩ := mem_cells.mp h₅
      apply le_trans _ (hB x hx.1 y hy.1 hx.2 hy.2)
      apply Finset.card_le_card
      intro E he
      obtain ⟨h₆,h₇⟩ := Finset.mem_inter.mp he
      obtain ⟨u,hu,eu⟩ := mem_cells.mp h₆
      obtain ⟨v,hv,ev⟩ := mem_cells.mp h₇
      have ht : Continuous (eval t) := by unfold eval det; fun_prop
      obtain ⟨z,hz,ez⟩ := (hX.inter (convex_cell F E)).isPreconnected.intermediate_value
        (a := u) (b := v) ⟨hu.1,eu⟩ ⟨hv.1,ev⟩ ht.continuousOn
        (show 0 ∈ Set.Icc (eval t u) (eval t v) from ⟨le_of_lt hu.2,hv.2⟩)
      exact mem_cells.mpr ⟨z,⟨hz.1,ez⟩,hz.2⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  calc
    _ ≤ A.card + (D.image (insert t)).card :=
      (Finset.card_le_card h₁).trans (Finset.card_union_le ..)
    _ ≤ A.card + D.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := (Finset.card_union_add_card_inter A D).symm
    _ ≤ _ := Nat.add_le_add (Finset.card_le_card h₂) h₃

private theorem parallel {a b c : ℂ} (ha : a ≠ 0) (hb : det a b = 0) (hc : det a c = 0) :
    det b c = 0 := by
  by_cases h : a.re = 0
  · have hi : a.im ≠ 0 := fun e => ha (Complex.ext h e)
    apply (mul_eq_zero.mp (show a.im * det b c = 0 from ?_)).resolve_left hi
    unfold det at *
    linear_combination b.im * hc - c.im * hb
  · apply (mul_eq_zero.mp (show a.re * det b c = 0 from ?_)).resolve_left h
    unfold det at *
    linear_combination b.re * hc - c.re * hb

private theorem linear_count (F : Finset Test) (s : Test) (hs : s.1 ≠ 0) :
    (cells F {z | eval s z = 0}).card ≤ F.card + 1 := by
  let X := {z | eval s z = 0}
  have hX : Convex ℝ X := by
    intro x hx y hy a b _ _ he
    change eval s _ = 0
    rw [eval_affine _ _ _ he,show eval s x = 0 from hx,show eval s y = 0 from hy]
    ring
  induction F using Finset.induction_on with
  | empty =>
    apply Finset.card_le_one.mpr
    intro A ha B hb
    obtain ⟨_,_,rfl⟩ := mem_cells.mp ha
    obtain ⟨_,_,rfl⟩ := mem_cells.mp hb
    simp [code]
  | @insert t F ht ih =>
    rw [Finset.card_insert_of_notMem ht]
    refine (cut F t X hX (B := 1) ?_).trans (Nat.add_le_add_right ih 1)
    intro x hx y hy ex ey
    apply Finset.card_le_one.mpr
    intro A ha B hb
    obtain ⟨u,⟨hu,eu⟩,rfl⟩ := mem_cells.mp ha
    obtain ⟨v,⟨hv,ev⟩,rfl⟩ := mem_cells.mp hb
    suffices u=v by rw [this]
    by_contra hn
    have eq {t : Test} {x y : ℂ} (h : eval t x = 0) (g : eval t y = 0) :
        det t.1 (x-y) = 0 := by
      simp only [eval,det,sub_re,sub_im] at *
      linear_combination h - g
    have h₁ := parallel hs (eq (t := s) (x := u) (y := v) hu hv)
      (eq (t := s) (x := x) (y := y) hx hy)
    have h₂ := eq (t := t) (x := u) (y := v) eu ev
    rw [det_swap,neg_eq_zero] at h₂
    have h := parallel (sub_ne_zero.mpr hn) h₂ h₁
    have hxy : eval t x = eval t y := by
      simp only [eval,det,sub_re,sub_im] at h ⊢
      linear_combination h
    exact ex.not_ge (hxy.symm ▸ ey)

/-- The number of actual sign patterns, with a fixed choice on equality.
Repeated tests, parallel lines and concurrent lines are all allowed. -/
theorem cell_count (F : Finset Test) : (cells F univ).card ≤ (F.card+1)^2 := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,zero_add,one_pow]
    apply Finset.card_le_one.mpr
    intro A ha B hb
    obtain ⟨_,_,rfl⟩ := mem_cells.mp ha
    obtain ⟨_,_,rfl⟩ := mem_cells.mp hb
    simp [code]
  | @insert t F ht ih =>
    have h : (cells (insert t F) univ).card ≤ (cells F univ).card + (F.card+1) := by
      apply cut _ _ _ convex_univ
      intro x _ y _ hx hy
      have ht' : t.1 ≠ 0 := by
        intro h
        simp [eval,det,h] at hx hy
        exact hx.not_ge hy
      rw [Set.univ_inter]
      exact linear_count _ _ ht'
    rw [Finset.card_insert_of_notMem ht]
    exact h.trans (by nlinarith)

end Poly.Signed.Flow
