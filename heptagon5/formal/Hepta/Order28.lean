module
public import Hepta.SmallBlock

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset

variable {ι : Type*} {m : ℕ} {f : ι → ℂ} {s t : Finset ι}

theorem off_seven (hm : 0 < m) (h3 : ¬3 ∣ m) (hf : ∀ i, f i^m = 1)
    (hs : s.card = 3 ∨ s.card = 4) (hc : s.card + t.card = 5)
    (h : sqSum s f = sqSum t f) (hn : sqSum s (raise f 7) ≠ sqSum t (raise f 7)) :
    s.card = 3 ∧ SamePower s f 7 ∧
    ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (f i/f j)^14 = -1 := by
  obtain ⟨a,ha,he⟩ := lift_values hm hf
  have := cyc_ext hm
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ (Cyc m)
  have h₀ : sqSum s a = sqSum t a := Subtype.ext (by simpa [sqSum,he] using h)
  rw [← sq_equiv he,← sq_equiv he] at hn
  have hn' : sqSum s (raise a 7) ≠ sqSum t (raise a 7) := fun eq => hn (by rw [eq])
  have ha' (i) : IsOfFinOrder (a i) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hm,ha i⟩
  rcases hs with hs|hs
  · have ht : t.card = 2 := by omega
    have hh := (three hs ht ha' h₀).resolve_left hn'
    have hp (i) : (raise a 7 i)^m = 1 := by rw [raise,pow_right_comm,ha,one_pow]
    obtain ⟨h₁,h₂,_⟩ := pattern hm h3 hp hs ht hh
    refine ⟨hs,fun i hi j hj => ?_,fun i hi j hj hij => ?_⟩
    · simpa [raise,he] using congrArg (fun x : Cyc m => (x:ℂ)) (h₁ i hi j hj)
    · rw [show 14 = 7*2 from rfl,pow_mul,div_pow]
      simpa [raise,he] using congrArg (fun x : Cyc m => (x:ℂ)) (h₂ i hi j hj hij)
  · have ht : t.card = 1 := by omega
    rw [one ht ha'] at h₀
    exact (hn' ((four hs ha' h₀).trans (one ht (fin_raise ha' 7)).symm)).elim

structure Exceptional (s t : Finset ι) (f : ι → ℂ) : Prop where
  size : s.card = 3
  two : t.card = 2
  seven : ∀ i ∈ s, f i ^ 7 = 1
  four : ∀ i ∈ t, f i ^ 4 = 1
  cross : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (f i/f j)^2 = -1
  value : sqSum s f = 2

theorem exceptional (hm : 0 < m) (h3 : ¬3 ∣ m) (hf : ∀ i, f i^m = 1)
    (hs : s.card = 3 ∨ s.card = 4) (hc : s.card + t.card = 5) (hu : ∀ i, i ∈ s ∨ i ∈ t)
    (hs' : ∃ i ∈ s, f i = 1) (ht' : ∃ i ∈ t, f i = 1)
    (h : sqSum s f = sqSum t f) (hn : sqSum s (raise f 7) ≠ sqSum t (raise f 7)) :
    Exceptional s t f := by
  classical
  obtain ⟨hs,h₇,h₁₄⟩ := off_seven hm h3 hf hs hc h hn
  have ht : t.card = 2 := by omega
  obtain ⟨r,hr,hr'⟩ := hs'
  obtain ⟨w,hw,hw'⟩ := ht'
  have hse (i) (hi : i ∈ s) : f i ^ 7 = 1 := (h₇ i hi r hr).trans (by rw [hr',one_pow])
  have h₂₈ (i) : f i ^ 28 = 1 := by
    rcases hu i with hi|hi
    · rw [show 28 = 7*4 from rfl,pow_mul,hse i hi,one_pow]
    by_cases hiw : i = w
    · rw [hiw,hw',one_pow]
    have ht' := h₁₄ i hi w hw hiw
    rw [hw',div_one] at ht'
    rw [show 28 = 14*2 from rfl,pow_mul,ht']
    norm_num
  have h₁₅ : sqSum t (raise f 15) = sqSum t f := by
    have heq : sqSum s (raise f 15) = sqSum s f := by
      apply sq_congr
      intro i hi
      rw [raise,show 15=7*2+1 from rfl,pow_succ,pow_mul,hse i hi,one_pow,one_mul]
    exact (sq_aut (by decide : 0 < 28) (by decide : Nat.Coprime 15 28) h₂₈ h).symm.trans
      (heq.trans h)
  have hnz (i) := nonzero hm (hf i)
  obtain ⟨u,v,huv,htv⟩ := card_eq_two.mp ht
  have hx := h₁₄ u (by simp [htv]) v (by simp [htv]) huv
  have he : pair ((f u/f v)^15) = pair (f u/f v) := by
    simp only [htv,sqSum,raise,sum_insert (by simp [huv] : u ∉ ({v} : Finset ι)),sum_singleton] at h₁₅
    rw [div_pow,← pair_ratio (pow_ne_zero _ (hnz u)) (pow_ne_zero _ (hnz v)),
      ← pair_ratio (hnz u) (hnz v)]
    exact h₁₅
  rw [pow_succ,hx,neg_one_mul,pair_neg] at he
  have hpair : pair (f u/f v) = 2 := by linear_combination - he/2
  have hq : (f u/f v)^2 = -1 := by
    have hp : tracePair (f u/f v) = 0 := by unfold pair at hpair; linear_combination hpair
    have hh := congrArg (fun x => x * (f u/f v)) hp
    simp only [tracePair,add_mul,inv_mul_cancel₀ (div_ne_zero (hnz u) (hnz v)),zero_mul] at hh
    linear_combination hh
  have hq' : (f v/f u)^2 = -1 := by rw [← inv_div,inv_pow,hq,inv_neg,inv_one]
  have hcross : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (f i/f j)^2 = -1 := by
    simp [htv,hq,hq']
  refine ⟨hs,ht,hse,fun i hi => ?_,hcross,?_⟩
  · by_cases hiw : i = w
    · rw [hiw,hw',one_pow]
    have e := hcross i hi w hw hiw
    rw [hw',div_one] at e
    rw [show 4 = 2*2 from rfl,pow_mul,e]
    norm_num
  · rw [h,htv,sqSum]
    simpa [huv] using (pair_ratio (hnz u) (hnz v)).trans hpair

theorem Exceptional.order (h : Exceptional s t f) {n : ℕ} (hf : ∀ i, f i ^ n = 1) : 28 ∣ n := by
  classical
  obtain ⟨u,v,huv,hu⟩ := card_eq_two.mp h.two
  have h₄ := four_dvd (h.cross u (by simp [hu]) v (by simp [hu]) huv)
    (m := n) (by rw [div_pow,hf,hf,div_one])
  suffices h₇ : 7 ∣ n from (show Nat.Coprime 4 7 by decide).mul_dvd_of_dvd_of_dvd h₄ h₇
  by_contra hn
  have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hn
  have he : sqSum s f = sqSum s (fun _ => 1) :=
    sq_congr (fun i hi => coprime_one hc (h.seven i hi) (hf i))
  rw [h.value,sqSum] at he
  norm_num [h.size] at he

end Hepta.Num

