module
public import Hepta.Grades

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Function Finset AddMonoidAlgebra Complex

def evalOne : R →+* ℂ := liftNCRingHom (RingHom.id _) 1 (fun _ _ => Commute.all ..)
scoped instance : CharZero R where
  cast_injective m n h := Nat.cast_injective (R := ℂ) (by simpa using congrArg evalOne h)

/-! Three unit monomials with sum zero have the same cube. -/
variable {x y z : R}

theorem triangle (hx : Pulse x) (hy : Pulse y) (hz : Pulse z) (he : x+y+z = 0) :
    x^3 = y^3 := by
  have h₁ : (x+y) * dagger (x+y) = 1 := by
    rw [eq_neg_of_add_eq_zero_left he]
    exact hz.neg
  rw [map_add] at h₁
  have e : x^2 + x*y + y^2 = 0 := by
    unfold Pulse at hx hy
    linear_combination x*y*h₁ - (x*y+y^2)*hx - (x^2+x*y)*hy
  linear_combination (x-y)*e

theorem triangle_all (hx : Pulse x) (hy : Pulse y) (hz : Pulse z) (he : x+y+z = 0) :
    x^3 = y^3 ∧ x^3 = z^3 :=
  ⟨triangle hx hy hz he, triangle hx hz hy (by linear_combination he)⟩

theorem triangle_seven (hx : Pulse x) (hy : Pulse y) (hz : Pulse z) (he : x+y+z = 0) :
    x^7+y^7+z^7 = 0 := by
  obtain ⟨h₁,h₂⟩ := triangle_all hx hy hz he
  have hf (u : R) : u^7 = (u^3)^2*u := by ring
  rw [hf,hf y,hf z,← h₁,← h₂,← mul_add,← mul_add,he,mul_zero]

theorem triangle_cube_ne (hx : Pulse x) (hy : Pulse y) (hz : Pulse z) (he : x+y+z = 0) :
    x^3+y^3+z^3 ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := triangle_all hx hy hz he
  rw [← h₁,← h₂,show x^3+x^3+x^3=3*x^3 by ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx.ne)

theorem tied_sum_ne (hx : Pulse x) (hz : Pulse z) : x+x+z ≠ 0 := by
  intro e
  have hh : (x+x) * dagger (x+x) = 1 := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact hz.neg
  rw [map_add] at hh
  have h : (4 : R) = 1 := by
    unfold Pulse at hx
    linear_combination hh - 4*hx
  norm_num at h

def takeAt (d : ℚ) : R →+ R where
  toFun a := single d (a.coeff d)
  map_zero' := by simp
  map_add' _ _ := by simp [single_add]

theorem At.get {d : ℚ} (h : At x d) : takeAt d x = x := h.self
theorem At.skip {d e : ℚ} (h : At x d) (he : e ≠ d) : takeAt e x = 0 := by
  change single e (x.coeff e) = (0:R)
  rw [h.off he,single_zero]

variable {ι : Type*} {f : ι → R} {d : ι → ℚ}

theorem zero_group (s : Finset ι) (ha : ∀ i, At (f i) (d i)) (hs : ∑ i ∈ s, f i = 0) (a) :
    ∑ i ∈ s with d i = a, f i = 0 := by
  have he := congrArg (takeAt a) hs
  rw [map_sum,map_zero] at he
  rw [sum_filter]
  apply Eq.trans _ he
  apply sum_congr rfl
  intro i _
  by_cases h : d i = a
  · rw [← h,ite_eq_left rfl,(ha i).get]
  · rw [ite_eq_right h,(ha i).skip (Ne.symm h)]

theorem two_le (hp : ∀ i, Pulse (f i)) {s : Finset ι} (hs : ∑ i ∈ s, f i = 0)
    (hne : s.Nonempty) : 2 ≤ s.card := by
  have hh := card_pos.mpr hne
  by_contra hn
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : s.card = 1)
  rw [sum_singleton] at hs
  exact (hp i).ne hs

theorem short_seven (hp : ∀ i, Pulse (f i)) {s : Finset ι} (hs : ∑ i ∈ s, f i = 0)
    (hl : 2 ≤ s.card) (hu : s.card ≤ 3) : ∑ i ∈ s, f i ^ 7 = 0 := by
  classical
  rcases (by omega : s.card = 2 ∨ s.card = 3) with h|h
  · obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp h
    simp only [sum_insert (by simp [hne] : i ∉ ({j} : Finset ι)),sum_singleton] at hs ⊢
    rw [eq_neg_of_add_eq_zero_left hs,Odd.neg_pow (by decide : Odd 7),neg_add_cancel]
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp h
    simp [hij,hik,hjk,← add_assoc] at hs ⊢
    exact triangle_seven (hp i) (hp j) (hp k) hs

theorem split_five [Fintype ι] (hc : Fintype.card ι = 5)
    (hp : ∀ i, Pulse (f i)) (ha : ∀ i, At (f i) (d i)) (hs : ∑ i, f i = 0)
    {i j} (hne : d i ≠ d j) :
    2 ≤ #{k | d k = d i} ∧ #{k | d k = d i} ≤ 3 ∧
      ∑ k, f k ^ 7 = 0 := by
  let s := univ.filter (fun k => d k = d i)
  let t := univ.filter (fun k => ¬d k = d i)
  have h₁ : ∑ k ∈ s, f k = 0 := zero_group _ ha hs _
  have h₂ : ∑ k ∈ t, f k = 0 := by
    have h := sum_filter_add_sum_filter_not univ (fun k => d k = d i) f
    rw [hs,h₁,zero_add] at h
    exact h
  have h₃ := two_le hp h₁ ⟨i,by simp [s]⟩
  have h₄ := two_le hp h₂ ⟨j,by simp [t,hne.symm]⟩
  have h₅ : s.card + t.card = 5 := (card_filter_add_card_filter_not _).trans (card_univ.trans hc)
  have h₆ : s.card ≤ 3 := by omega
  refine ⟨h₃,h₆,?_⟩
  rw [← sum_filter_add_sum_filter_not univ (fun k => d k = d i),
    short_seven hp h₁ h₃ h₆,short_seven hp h₂ h₄ (by omega),add_zero]

theorem no_twin [Fintype ι] (hc : Fintype.card ι = 5)
    (hp : ∀ i, Pulse (f i)) (ha : ∀ i, At (f i) (d i)) (hs : ∑ i, f i = 0)
    {i j} (hne : i ≠ j) (he : f i = f j) (k : ι) : d i = d k := by
  classical
  by_contra hn
  let s := univ.filter (fun v => d v = d i)
  have h₁ : ∑ v ∈ s, f v = 0 := zero_group _ ha hs _
  have h₂ : s.card ≤ 3 := (split_five hc hp ha hs hn).2.1
  have h₃ : d i = d j := (ha i).same (he.symm ▸ ha j) (hp i).ne
  have hi : i ∈ s := by simp [s]
  have hj : j ∈ s.erase i := by simp [s,hne.symm,h₃]
  have h₄ : ((s.erase i).erase j).card ≤ 1 := by
    rw [card_erase_of_mem hj,card_erase_of_mem hi]
    omega
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj,← he] at h₁
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp h₄) with h|h
  · rw [card_eq_zero.mp h,sum_empty,zero_add,← two_mul] at h₁
    exact mul_ne_zero (by norm_num) (hp i).ne h₁
  · obtain ⟨l,hl⟩ := card_eq_one.mp h
    rw [hl,sum_singleton] at h₁
    exact tied_sum_ne (hp i) (hp l) (by linear_combination h₁)

end Hepta.Gr
