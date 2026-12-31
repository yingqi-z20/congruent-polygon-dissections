module

public import Poly.RotationSkew

@[expose] public section

/-! Select the first nonzero jumps as the direction leaves the outer
side. At least as many distinct vertex contacts as aligned pieces are
selected. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex
open scoped Real Classical

variable {n k : ℕ} {P : Set ℂ} {m u v t : ℝ}

def onset (m u : ℝ) := min u (π-m-u)

namespace Terminal

theorem first_range (h : Terminal n P m) (_hn : 5 ≤ n) (hu : u ∈ Ioo (0:ℝ) (step n)) :
    onset m u ∈ Ioo (0:ℝ) (step n) := by
  have hm := h.range.2
  unfold beta at hm
  exact ⟨lt_min hu.1 (by linarith [hu.2]),lt_of_le_of_lt (min_le_left _ _) hu.2⟩

theorem before (h : Terminal n P m) (ht : t < onset m u) : sample n P u t = 0 := by
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp ht
  rw [sample,h.outside _ (.inr (by linarith)),h.outside _ (.inl (by linarith)),sub_self]

theorem at_first (h : Terminal n P m) :
    sample n P u (onset m u) = if u = π-m-u then 2 else 1 := by
  rcases lt_trichotomy u (π-m-u) with he|he|he
  · rw [onset,min_eq_left he.le,sample,sub_self,h.first,h.outside _ (.inr (by linarith)),
      ite_eq_right he.ne]
    decide
  · rw [onset,min_eq_left he.le,sample,sub_self,h.first,
      show π-u-u = m by linarith,h.last,ite_eq_left he]
    decide
  rw [onset,min_eq_right he.le,sample,show π-(π-m-u)-u = m by ring,h.last,
    h.outside _ (.inl (by linarith)),ite_eq_right he.ne',sub_zero]

theorem first_eq (h : Terminal n P m) (he : onset m u = onset m v) :
    u=v ∨ step n < u+v := by
  have hh := h.range.2
  unfold beta at hh
  unfold onset at he
  rcases min_choice u (π-m-u) with h₁ | h₁ <;>
    rcases min_choice v (π-m-v) with h₂ | h₂ <;>
    rw [h₁,h₂] at he
  · exact .inl he
  · exact .inr (by linarith)
  · exact .inr (by linarith)
  exact .inl (by linarith)

end Terminal

private theorem small_dvd {c : ℕ} (hc : 6 ≤ c) : ¬ (c:ℤ) ∣ 4 := by
  intro h
  have he := Int.le_of_dvd (by decide : (0:ℤ) < 4) h
  omega


/-- In the double-jump case every offset would be identical. The
congruences at the first jump and the outer turn then give c ∣ 4. -/
theorem select {ι : Type} (S : Finset ι) (θ : ι → ℝ) (h : Terminal n P m)
    (hn : 5 ≤ n) (hr : ∀ i ∈ S, θ i ∈ Ioo (0:ℝ) (step n))
    (c : ℕ) (hc : 6 ≤ c) (L : ℝ → ℤ)
    (hb : ∀ t ∈ Ioc (0:ℝ) (step n),
      (c:ℤ)*L t + (∑ i ∈ S, sample n P (θ i) t) = 2*bit (t=step n)) :
    ∃ J ⊆ S, c ≤ J.card ∧ ∀ i ∈ J, ∀ j ∈ J, θ i = θ j ∨ step n < θ i + θ j := by
  have he := hb (step n) ⟨(beta_bounds hn).1,le_rfl⟩
  rw [bit_true rfl,mul_one] at he
  have hs : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty,add_zero] at he
    exact small_dvd hc ⟨2 * L (step n),by linarith⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image S (fun i => onset m (θ i)) hs
  let b := onset m (θ p)
  have hlow (i) (hi : i ∈ S) : b ≤ onset m (θ i) := hmin i hi
  have hbr : b ∈ Ioo (0:ℝ) (step n) := h.first_range hn (hr p hp)
  have h₀ := hb b ⟨hbr.1,hbr.2.le⟩
  rw [bit_false hbr.2.ne,mul_zero] at h₀
  have hunit (i) (hi : i ∈ S) (hx : onset m (θ i) = b) : sample n P (θ i) b = 1 := by
    have ha := h.at_first (u := θ i)
    rw [hx] at ha
    by_cases hh : θ i = π-m-θ i
    · rw [ite_eq_left hh] at ha
      rw [onset,min_eq_left hh.le] at hx
      have heq (j) (hj : j ∈ S) : θ j = θ i := by
        have hle := le_min_iff.mp (hlow j hj)
        linarith [hle.1,hle.2]
      have hs' (t) : (∑ j ∈ S, sample n P (θ j) t) = S.card * sample n P (θ i) t := by
        rw [Finset.sum_congr rfl (fun j hj => congrArg (fun y => sample n P y t) (heq j hj)),
          Finset.sum_const,nsmul_eq_mul]
      rw [hs',ha] at h₀
      rw [hs'] at he
      exact (small_dvd hc ⟨2*L (step n)-L b*sample n P (θ i) (step n),by
        linear_combination (sample n P (θ i) (step n))*h₀ - 2*he⟩).elim
    exact ha.trans (ite_eq_right hh)

  let J := S.filter (fun i => onset m (θ i) = b)
  have hJ : J ⊆ S := Finset.filter_subset _ _
  have hspec (i) (hi : i ∈ J) : onset m (θ i) = b := (Finset.mem_filter.mp hi).2
  have hpos : 0 < J.card := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hrest (i) (hi : i ∈ S) (ho : i ∉ J) : sample n P (θ i) b = 0 :=
    h.before ((hlow i hi).lt_of_ne (fun he' => ho (Finset.mem_filter.mpr ⟨hi,he'.symm⟩)))
  rw [← Finset.sum_subset hJ hrest,Finset.sum_congr rfl
    (fun i hi => hunit i (hJ hi) (hspec i hi)),Finset.sum_const,nsmul_eq_mul,mul_one] at h₀
  have hc' : (c:ℤ) ∣ J.card := ⟨-L b,by linarith⟩
  have hle := Int.le_of_dvd (by exact_mod_cast hpos : (0:ℤ) < J.card) hc'
  exact ⟨J,hJ,by exact_mod_cast hle,fun i hi j hj => h.first_eq ((hspec i hi).trans
    (hspec j hj).symm)⟩

namespace Views

variable {D : Dissection n k} {c a : ℂ} {w : ℝ} (V : Views D c w)

theorem selection (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    ∃ s, ∃ J ⊆ V.touches a, (V.along a).card ≤ J.card ∧
      ∀ i ∈ J, ∀ j ∈ J, V.offset s a i = V.offset s a j ∨
        step n < V.offset s a i + V.offset s a j := by
  obtain ⟨s,m,hm⟩ := V.terminal hn hk
  exact ⟨s,select _ _ hm hn (fun _ hi => V.offset_range hn ha hi s)
    _ (V.six hn hk ha) V.unitLoad (fun _ ht => V.balance hn ha ht s)⟩

end Views
end Poly.Rotation
