module
public import Hepta.TwinTrace

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset
variable {K ι : Type*} [Field K] {s t : Finset ι} {f : ι → K} {k : ℕ}

theorem sq_ratio {i} (hf : ∀ j, IsOfFinOrder (f j)) (s : Finset ι) :
    sqSum s (fun j => f j / f i) = sqSum s f := sq_scale (fin_ne (hf _)) _

theorem fin_ratio (hf : ∀ j, IsOfFinOrder (f j)) (i j) : IsOfFinOrder (f i / f j) := by
  rw [div_eq_mul_inv]
  exact (hf _).mul (inv_fin (hf _))

theorem same_ratio (hf : ∀ j, IsOfFinOrder (f j)) (i)
    (h : ∀ j ∈ s, (f j / f i)^k = 1) : SamePower s f k := by
  have he (j) (hj : j ∈ s) : f j^k = f i^k := by
    have ha := h j hj
    rw [div_pow] at ha
    exact (div_eq_one_iff_eq (pow_ne_zero k (fin_ne (hf _)))).mp ha
  exact fun j hj l hl => (he j hj).trans (he l hl).symm

theorem same_raised (h : SamePower s (raise f 7) k) : SamePower s f (7*k) := by
  intro i hi j hj
  rw [pow_mul,pow_mul]
  exact h i hi j hj

variable [DecidableEq ι]

theorem rest (s : Finset ι) {i j} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ v : Finset ι, s = insert i (insert j v) ∧ i ∉ v ∧ j ∉ v ∧ v.card+2=s.card := by
  have ht : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  refine ⟨(s.erase i).erase j,by rw [insert_erase ht,insert_erase hi],
    by simp,by simp,?_⟩
  have h₁ := card_erase_add_one ht
  have h₂ := card_erase_add_one hi
  omega

variable [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]

omit [DecidableEq ι] in
theorem against_two (hf : ∀ j, IsOfFinOrder (f j)) (hs : s.card = 3)
    (h : sqSum s f = 4 ∨ sqSum s f - 4 = 7) : SamePower s f 6 := by
  classical
  obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := card_eq_three.mp hs
  rw [← sq_ratio (i:=i) hf] at h
  simp [sqSum,hij,hil,hjl,fin_ne (hf i),← add_assoc,-inv_div] at h
  obtain ⟨ha,hb⟩ := twin_two (fin_ratio hf j i) (fin_ratio hf l i) h
  apply same_ratio hf i
  simp [ha,hb,fin_ne (hf i)]

omit [DecidableEq ι] [CharZero K] in
theorem against_three (hf : ∀ j, IsOfFinOrder (f j)) (ht : t.card = 2)
    {x : K} (hx : IsOfFinOrder x)
    (h : (2+x)*(2+x⁻¹) = sqSum t f ∨ (2+x)*(2+x⁻¹) - sqSum t f = 7) :
    (x^6=1 ∧ SamePower t f 6) ∨ (x^4=1 ∧ SamePower t f 4) := by
  classical
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
  rw [← sq_ratio (i:=i) hf] at h
  simp [sqSum,hij,fin_ne (hf i),-inv_div] at h
  have hn := fin_ratio hf j i
  have ht : (x^6=1 ∧ (f j / f i)^6=1) ∨ (x^4=1 ∧ (f j / f i)^4=1) := by
    rcases h with h|h
    · exact .inl (twin_three hx hn h)
    exact twin_peak hx hn h
  rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨ha,same_ratio hf i (by simp [hb,fin_ne (hf i)])⟩
  exact .inr ⟨ha,same_ratio hf i (by simp [hb,fin_ne (hf i)])⟩

theorem twin_power (hf : ∀ l, IsOfFinOrder (f l))
    (hc : s.card + t.card = 5) (ht : t.Nonempty)
    {i j} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (he : f i^7 = f j^7)
    (h : sqSum s f = sqSum t f) :
    (SamePower s f 42 ∧ SamePower t f 42) ∨ (SamePower s f 28 ∧ SamePower t f 28) := by
  let a := raise f 7
  have ha : ∀ v, IsOfFinOrder (a v) := fin_raise hf 7
  have hh : a j = a i := he.symm
  have hn := fin_ne (ha i)
  obtain ⟨v,rfl,hiv,hjv,hc'⟩ := rest s hi hj hij
  have hpos := card_pos.mpr ht
  rcases (by omega : v.card = 0 ∨ v.card = 1 ∨ v.card = 2) with h₀|h₁|h₂
  · have h3 : t.card = 3 := by omega
    have he' := three h3 (by omega) hf h.symm
    have hr : sqSum t a = 4 ∨ sqSum t a - 4 = 7 := by
      have hw : sqSum (insert i (insert j v)) a = 4 := by
        rw [← sq_ratio (i:=i) ha,card_eq_zero.mp h₀]
        simp [sqSum,hij,hh,hn]
        norm_num
      rw [← hw]
      exact he'
    left
    refine ⟨same_raised (k:=6) (same_ratio (f:=a) ha i ?_),same_raised (against_two ha h3 hr)⟩
    simp [card_eq_zero.mp h₀,hh,hn]
  · have h2 : t.card = 2 := by omega
    have he' := three (by omega) h2 hf h
    obtain ⟨l,rfl⟩ := card_eq_one.mp h₁
    have hw : sqSum (insert i (insert j {l})) a = (2+a l/a i)*(2+(a l/a i)⁻¹) := by
      rw [← sq_ratio (i:=i) ha]
      simp only [sqSum,sum_insert (show i ∉ insert j ({l}:Finset ι) by simp [hij,hiv]),
        sum_insert hjv,sum_singleton,hh,div_self hn,inv_one]
      ring
    have hr := against_three ha h2 (fin_ratio ha l i) (by rw [← hw]; exact he')
    rcases hr with ⟨e,w⟩|⟨e,w⟩
    · exact .inl ⟨same_raised (k:=6) (same_ratio (f:=a) ha i (by simp [hh,hn,e])),same_raised w⟩
    exact .inr ⟨same_raised (k:=4) (same_ratio (f:=a) ha i (by simp [hh,hn,e])),same_raised w⟩
  · have h1 : t.card = 1 := by omega
    rw [one h1 hf] at h
    have he' : sqSum (insert i (insert j v)) a = 1 := four (by omega) hf h
    obtain ⟨l,r,hlr,rfl⟩ := card_eq_two.mp h₂
    rw [← sq_ratio (i:=i) ha] at he'
    simp only [sqSum,sum_insert (show i ∉ insert j ({l,r}:Finset ι) by simp [hij,hiv]),
      sum_insert hjv,sum_insert (show l ∉ ({r}:Finset ι) by simp [hlr]),sum_singleton,
      hh,div_self hn,inv_one] at he'
    obtain ⟨ha₁,ha₂⟩ := twin_four (fin_ratio ha l i) (fin_ratio ha r i) (by linear_combination he')
    obtain ⟨v,rfl⟩ := card_eq_one.mp h1
    left
    exact ⟨same_raised (k:=6) (same_ratio (f:=a) ha i (by simp [hh,hn,ha₁,ha₂])),by simp [SamePower]⟩

end Hepta.Num
