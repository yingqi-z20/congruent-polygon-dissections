module

public import Poly.Basic

@[expose] public section

/-! Finite sums in real powers of a formal variable, as used by the
fixed-axis obstruction in `triangle_more/result/axes.md`. The support
bounds below include both endpoints, even when their coefficients vanish. -/
noncomputable section
namespace Poly.TriAxis
open AddMonoidAlgebra

abbrev Series := AddMonoidAlgebra ℝ ℝ

def C : ℝ →+* Series := singleZeroRingHom
def Y (t : ℝ) : Series := single t 1
def rev : Series ≃+* Series := mapDomainRingEquiv ℝ (AddEquiv.neg ℝ)
def mass : Series →+* ℝ := liftNCRingHom (RingHom.id ℝ) 1 (fun _ _ => Commute.all ..)

variable {P Q : Series} {a b c d x : ℝ}

theorem series_ext (h : ∀ x, P.coeff x = Q.coeff x) : P = Q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

theorem series_ne (h : P.coeff x ≠ 0) : P ≠ 0 := by
  rintro rfl
  exact h rfl

theorem coeff_C (a x : ℝ) : (C a).coeff x = if x = 0 then a else 0 :=
  Finsupp.single_apply

theorem coeff_Y (a x : ℝ) : (Y a).coeff x = if x = a then 1 else 0 :=
  Finsupp.single_apply

@[simp] theorem coeff_C_mul (a : ℝ) (P : Series) (x : ℝ) :
    (C a * P).coeff x = a * P.coeff x := coeff_single_zero_mul ..

@[simp] theorem coeff_Y_mul (a : ℝ) (P : Series) (x : ℝ) :
    (Y a * P).coeff x = P.coeff (x-a) := by
  rw [Y,coeff_single_mul_apply,one_mul,sub_eq_neg_add]

@[simp] theorem coeff_rev (P : Series) (x : ℝ) :
    (rev P).coeff x = P.coeff (-x) := by
  rw [rev,coeff_mapDomainRingEquiv,Finsupp.equivMapDomain_apply]
  rfl

@[simp] theorem Y_zero : Y 0 = 1 := one_def.symm

theorem Y_mul (a b : ℝ) : Y a * Y b = Y (a+b) := by simp [Y,single_mul_single]

@[simp] theorem rev_Y (x : ℝ) : rev (Y x) = Y (-x) := by
  rw [Y,rev,mapDomainRingEquiv_single]; rfl

@[simp] theorem rev_C (x : ℝ) : rev (C x) = C x := by
  apply series_ext
  simp [coeff_C]

@[simp] theorem rev_rev (P : Series) : rev (rev P) = P := by
  apply series_ext
  simp

@[simp] theorem mass_Y (x : ℝ) : mass (Y x) = 1 := by simp [Y,mass,liftNCRingHom_single]

@[simp] theorem mass_C (x : ℝ) : mass (C x) = x := by
  change mass (single 0 x) = x
  simp [mass,liftNCRingHom_single]

@[simp] theorem mass_rev (P : Series) : mass (rev P) = mass P := by
  induction P using induction_linear with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | single x a => simp [rev,mapDomainRingEquiv_single,mass,liftNCRingHom_single]

/-- The Euler derivative sends a term at height x to x times that term. -/
def deriv (P : Series) : Series := ofCoeff <|
  Finsupp.onFinset P.coeff.support (fun x => x * P.coeff x) (by
    intro x hx
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hx))

@[simp] theorem coeff_deriv (P : Series) (x : ℝ) :
    (deriv P).coeff x = x * P.coeff x := rfl

@[simp] theorem deriv_zero : deriv 0 = 0 := by apply series_ext; simp

theorem deriv_add (P Q : Series) : deriv (P+Q) = deriv P + deriv Q := by
  apply series_ext
  simp [mul_add]

theorem deriv_sub (P Q : Series) : deriv (P-Q) = deriv P - deriv Q := by
  apply series_ext
  simp [mul_sub]

theorem deriv_single (x a : ℝ) : deriv (single x a) = single x (x*a) := by
  apply series_ext
  intro y
  rw [coeff_deriv,coeff_single,Finsupp.single_apply,coeff_single,Finsupp.single_apply]
  split <;> simp_all

@[simp] theorem deriv_one : deriv 1 = 0 := by rw [one_def,deriv_single]; simp

theorem deriv_Y (x : ℝ) : deriv (Y x) = C x * Y x := by
  apply series_ext
  intro y
  rw [coeff_deriv,coeff_C_mul,coeff_Y]
  split <;> simp_all

theorem deriv_mul (P Q : Series) : deriv (P*Q) = deriv P * Q + P * deriv Q := by
  induction P using induction_linear with
  | zero => simp
  | add _ _ h g => rw [add_mul,deriv_add,h,g,deriv_add,add_mul,add_mul]; ring
  | single x a =>
    induction Q using induction_linear with
    | zero => simp
    | add _ _ h g => rw [mul_add,deriv_add,h,g,deriv_add,mul_add,mul_add]; ring
    | single y b =>
      rw [single_mul_single,deriv_single,deriv_single,deriv_single,
        single_mul_single,single_mul_single,← single_add]
      ring_nf

def Band (P : Series) (a b : ℝ) : Prop := ∀ x, P.coeff x ≠ 0 → a ≤ x ∧ x ≤ b

theorem Band.zero (h : Band P a b) (hx : x < a ∨ b < x) : P.coeff x = 0 := by
  by_contra he
  obtain ⟨h₁,h₂⟩ := h x he
  exact hx.elim (not_lt_of_ge h₁) (not_lt_of_ge h₂)

theorem Band.add (h : Band P a b) (g : Band Q a b) : Band (P+Q) a b := by
  intro x hx
  by_cases hp : P.coeff x = 0
  · apply g
    simpa [hp] using hx
  exact h x hp

theorem Band.sub (h : Band P a b) (g : Band Q a b) : Band (P-Q) a b := by
  intro x hx
  by_cases hp : P.coeff x = 0
  · apply g
    simpa [hp] using hx
  exact h x hp

theorem Band.deriv (h : Band P a b) : Band (deriv P) a b :=
  fun x hx => h x (right_ne_zero_of_mul (show x * P.coeff x ≠ 0 from hx))

theorem Band.reflect (h : Band P 0 d) : Band (Y d * rev P) 0 d := by
  intro x hx
  rw [coeff_Y_mul,coeff_rev] at hx
  have hh := h _ hx
  constructor <;> linarith

theorem Band.mul (h : Band P a b) (g : Band Q c d) : Band (P*Q) (a+c) (b+d) := by
  intro x hx
  contrapose! hx
  rw [coeff_mul_apply_left,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro y hy
  have hh := h y (Finsupp.mem_support_iff.mp hy)
  rw [g.zero (x := -y+x) (by by_cases he : a+c ≤ x <;> grind),mul_zero]

theorem Band.lo (h : Band P a b) (g : Band Q c d) :
    (P*Q).coeff (a+c) = P.coeff a * Q.coeff c := by
  apply coeff_mul_add_of_uniqueAdd
  intro x y hx hy he
  have hx' := (h x (Finsupp.mem_support_iff.mp hx)).1
  have hy' := (g y (Finsupp.mem_support_iff.mp hy)).1
  constructor <;> linarith

theorem Band.hi (h : Band P a b) (g : Band Q c d) :
    (P*Q).coeff (b+d) = P.coeff b * Q.coeff d := by
  apply coeff_mul_add_of_uniqueAdd
  intro x y hx hy he
  have hx' := (h x (Finsupp.mem_support_iff.mp hx)).2
  have hy' := (g y (Finsupp.mem_support_iff.mp hy)).2
  constructor <;> linarith

theorem Band.at_zero (h : Band P 0 b) (g : Band Q 0 d) :
    (P*Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by simpa using h.lo g

/-- Both extremes of the support add under multiplication. -/
theorem Band.factor (h : Band P a b) (ha : P.coeff a ≠ 0) (hb : P.coeff b ≠ 0)
    (hg : Band (P*Q) (a+c) (b+d)) : Band Q c d := by
  intro x hx
  have hs := Finsupp.mem_support_iff.mpr hx
  have hn : Q.coeff.support.Nonempty := ⟨_,hs⟩
  let u := Q.coeff.support.min' hn
  let v := Q.coeff.support.max' hn
  have hb' : Band Q u v := by
    intro y hy
    have hy' := Finsupp.mem_support_iff.mpr hy
    exact ⟨Finset.min'_le _ _ hy', Finset.le_max' _ _ hy'⟩
  have hm : (P*Q).coeff (a+u) ≠ 0 := by
    rw [h.lo hb']
    exact mul_ne_zero ha (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hn))
  have hM : (P*Q).coeff (b+v) ≠ 0 := by
    rw [h.hi hb']
    exact mul_ne_zero hb (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hn))
  exact ⟨(le_of_add_le_add_left (hg _ hm).1).trans (hb' x hx).1,
    (hb' x hx).2.trans (le_of_add_le_add_left (hg _ hM).2)⟩

theorem Band.constant (h : Band P a b) (ha : P.coeff a ≠ 0) (hb : P.coeff b ≠ 0)
    (hg : Band (P*Q) a b) : Q = C (Q.coeff 0) := by
  have hh : Band Q 0 0 := h.factor ha hb (by simpa)
  apply series_ext
  intro x
  rw [coeff_C]
  split
  · rename_i he
    rw [he]
  · exact hh.zero (by grind)

end Poly.TriAxis
