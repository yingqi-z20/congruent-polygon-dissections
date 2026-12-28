module
public import Hepta.PeakCollision

@[expose] public section
noncomputable section
namespace Hepta.Num
open Complex Finset Module
open scoped ComplexConjugate

variable {K ι : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {s t : Finset ι} {f : ι → K} {x y : K}

omit [CharZero K] in
theorem sharp_peak (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : (2+x)*(2+x⁻¹) - (1+y)*(1+y⁻¹) = 7) :
    (x^3 = -1 ∧ y^2=1) ∨ (x=1 ∧ y^2 = -1) := by
  have he : 5 + 2*pulseTrace x - (2 + pulseTrace y) = 7 := by
    unfold pulseTrace
    linear_combination h - mul_inv_cancel₀ (fin_ne hx) + mul_inv_cancel₀ (fin_ne hy)
  have hn : pulseTrace x = 2 ∨ pulseTrace x = 1 := by
    apply pos_trace hx
    intro σ
    have ht := congrArg σ he
    rw [map_sub,map_add,map_add,map_mul,map_ofNat,map_ofNat,map_ofNat,
      trace_real hx,trace_real hy] at ht
    have hu := congrArg Complex.re ht
    norm_num at hu
    linarith [(trace_le hy σ).1]
  rcases hn with ha|ha <;> rw [ha] at he
  · have hh : (x-1)^2 = 0 := by
      have hv := trace_quad hx
      rw [ha] at hv
      linear_combination hv
    have hb : pulseTrace y = 0 := by linear_combination -he
    have hv := trace_quad hy
    rw [hb] at hv
    exact .inr ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hh),by linear_combination hv⟩
  · have hv := trace_quad hx
    rw [ha] at hv
    have hb : pulseTrace y = -2 := by linear_combination -he
    have hw := trace_quad hy
    rw [hb] at hw
    have hz : (y+1)^2=0 := by linear_combination hw
    rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hz)]
    exact .inl ⟨by linear_combination (x+1)*hv,by norm_num⟩


omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem not_same {n} (hf : ∀ i, IsOfFinOrder (f i)) {i j} (hi : i ∈ s) (hj : j ∈ s)
    (h : (f i / f j)^n = -1) : ¬ SamePower s f n := by
  intro he
  rw [div_pow,he _ hi _ hj,div_self (pow_ne_zero _ (fin_ne (hf _)))] at h
  exact (by norm_num : (1:K) ≠ -1) h

theorem sharp_class (hf : ∀ i, IsOfFinOrder (f i)) (hs : s.card=3) (ht : t.card=2)
    (h : sqSum s f - sqSum t f = 7) :
    (SamePower s f 6 ∧ SamePower t f 2 ∧ ¬SamePower s f 3) ∨
    (SamePower s f 1 ∧ SamePower t f 4 ∧ ¬SamePower t f 2) := by
  classical
  obtain ⟨i,hi,j,hj,hij,e⟩ := peak_collision hf hs h
  obtain ⟨v,rfl,hiv,hjv,hc⟩ := rest s hi hj hij
  obtain ⟨l,rfl⟩ := card_eq_one.mp (show v.card=1 by omega)
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp ht
  have hw : sqSum (insert i (insert j {l})) f = (2+f l/f i)*(2+(f l/f i)⁻¹) := by
    rw [← sq_ratio (i:=i) hf]
    simp only [sqSum,sum_insert (show i ∉ insert j ({l}:Finset ι) by simp [hij,hiv]),
      sum_insert hjv,sum_singleton,← e,div_self (fin_ne (hf i)),inv_one]
    ring
  rw [hw,← sq_ratio (i:=p) hf {p,q}] at h
  simp [sqSum,hpq,fin_ne (hf p),-inv_div] at h
  rcases sharp_peak (fin_ratio hf l i) (fin_ratio hf q p) h with ⟨x,y⟩|⟨x,y⟩
  · have hx : (f l / f i)^6=1 := by rw [show 6=3*2 by decide,pow_mul,x]; norm_num
    exact .inl ⟨same_ratio hf i (by simp [← e,fin_ne (hf i),hx]),
      same_ratio hf p (by
        intro a ha
        rcases mem_insert.mp ha with rfl|h'
        · rw [div_self (fin_ne (hf _)),one_pow]
        rwa [mem_singleton.mp h']),
      not_same hf (i:=l) (j:=i) (by simp) (by simp) x⟩
  have hy : (f q / f p)^4=1 := by rw [show 4=2*2 by decide,pow_mul,y]; norm_num
  exact .inr ⟨same_ratio hf i (by simp [← e,fin_ne (hf i),x]),
    same_ratio hf p (by simp [hy,fin_ne (hf p)]),
    not_same hf (i:=q) (j:=p) (by simp) (by simp) y⟩

end Hepta.Num

