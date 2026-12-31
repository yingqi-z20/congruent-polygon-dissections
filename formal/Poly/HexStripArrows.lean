module

public import Poly.HexPlaneArrows

@[expose] public section

/-! A dissection in which a copy misses a pair of axes has a multiple
of three copies. The proof works for any number of faces per copy. -/

noncomputable section
namespace Poly.HexArrows

variable {k r N : ℕ}

private theorem cycle_equal {x y a b c : ℕ} (hN : 0 < N)
    (ha : x*a + y*c = N) (hb : x*b + y*a = N) (hc : x*c + y*b = N) :
    a = b ∧ b = c := by
  by_cases hx : x = 0
  · simp only [hx,zero_mul,zero_add] at ha hb hc
    have hy : 0 < y := Nat.pos_of_mul_pos_right (hb.trans_gt hN)
    exact ⟨Nat.mul_left_cancel hy (hb.trans hc.symm),Nat.mul_left_cancel hy (hc.trans ha.symm)⟩
  have h (a b c : ℕ) (ha : x*a + y*c = N) (hb : x*b + y*a = N)
      (hc : x*c + y*b = N) : a ≤ b := by
    by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero hx)
    have h₂ := Nat.lt_of_mul_lt_mul_left (show y*c < y*a by omega)
    have h₃ := Nat.mul_lt_mul_of_pos_left h₂ (Nat.pos_of_ne_zero hx)
    have h₄ := Nat.lt_of_mul_lt_mul_left (show y*c < y*b by omega)
    have h₅ := Nat.mul_lt_mul_of_pos_left h₄ (Nat.pos_of_ne_zero hx)
    have h₆ := Nat.mul_le_mul_left y h.le
    omega
  have h₁ := h a b c ha hb hc
  have h₂ := h b c a hb hc ha
  have h₃ := h c a b hc ha hb
  omega

/-- A row of counts with a missing entry, up to cyclic order. -/
private def Rotated (x y a b c : ℕ) : Prop :=
  (a = x ∧ b = y ∧ c = 0) ∨ (a = 0 ∧ b = x ∧ c = y) ∨ (a = y ∧ b = 0 ∧ c = x)

private theorem rotation_counts {x y a b c : ℕ} (h : Rotated x y a b c) :
    ∃ p q r : ℕ, p+q+r = 1 ∧ a = x*p+y*r ∧ b = x*q+y*p ∧ c = x*r+y*q := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨1,0,0,by simp⟩
  · exact ⟨0,1,0,by simp⟩
  · exact ⟨0,0,1,by simp⟩

private theorem three_dvd_rows {x y : ℕ} {a b c : Fin k → ℕ} (hN : 0 < N)
    (ha : ∑ s, a s = N) (hb : ∑ s, b s = N) (hc : ∑ s, c s = N)
    (h : ∀ s, Rotated x y (a s) (b s) (c s)) : 3 ∣ k := by
  choose p q r e he using fun s => rotation_counts (h s)
  simp_rw [fun i => (he i).1,Finset.sum_add_distrib,← Finset.mul_sum] at ha
  simp_rw [fun i => (he i).2.1,Finset.sum_add_distrib,← Finset.mul_sum] at hb
  simp_rw [fun i => (he i).2.2,Finset.sum_add_distrib,← Finset.mul_sum] at hc
  obtain ⟨h₁,h₂⟩ := cycle_equal hN ha hb hc
  have he' : (∑ i, p i) + (∑ i, q i) + (∑ i, r i) = k := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp [e]
  exact ⟨∑ i, p i,by omega⟩

private theorem third_axis (i j : Axis) (hij : i ≠ j) :
    ∃ l : Axis, i ≠ l ∧ j ≠ l ∧ ∀ x : Axis, x = i ∨ x = j ∨ x = l := by
  exact (show ∀ u v : Fin 3, u ≠ v →
    ∃ w : Fin 3, u ≠ w ∧ v ≠ w ∧ ∀ x : Fin 3, x = u ∨ x = v ∨ x = w by decide) i j hij

private theorem permutations {i j l : Axis} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hall : ∀ x : Axis, x = i ∨ x = j ∨ x = l) (g : Equiv.Perm Axis) :
    (g i = i ∧ g j = j ∧ g l = l) ∨ (g i = j ∧ g j = l ∧ g l = i) ∨
    (g i = l ∧ g j = i ∧ g l = j) ∨ (g i = l ∧ g j = j ∧ g l = i) ∨
    (g i = i ∧ g j = l ∧ g l = j) ∨ (g i = j ∧ g j = i ∧ g l = l) := by
  have h₁ := g.injective.ne hij
  have h₂ := g.injective.ne hil
  have h₃ := g.injective.ne hjl
  have hi := hall (g i)
  have hj := hall (g j)
  have hl := hall (g l)
  clear hall
  grind only

variable {U V : Fin k × Fin r → Axis} {a b c : Fin k} {g h : Equiv.Perm Axis} {i j l : Axis}

private def row (U V : Fin k × Fin r → Axis) (i j : Axis) (a : Fin k) : ℕ :=
  count (fun t : Fin r => (U (a,t) = i ∧ V (a,t) = j) ∨ (U (a,t) = j ∧ V (a,t) = i))

private theorem row_symm (U V : Fin k × Fin r → Axis) (i j : Axis) (a : Fin k) :
    row U V i j a = row U V j i a := by
  unfold row
  congr 1
  funext t
  exact propext or_comm

private theorem sum_row (U V : Fin k × Fin r → Axis) (i j : Axis) :
    ∑ a, row U V i j a =
      count (fun t => (U t = i ∧ V t = j) ∨ (U t = j ∧ V t = i)) := by
  unfold row count
  rw [Fintype.sum_prod_type]

private def Sends (U V : Fin k × Fin r → Axis) (a b : Fin k) (g : Equiv.Perm Axis) : Prop :=
  ∀ t : Fin r, U (b,t) = g (U (a,t)) ∧ V (b,t) = g (V (a,t))

private theorem Sends.id (U V : Fin k × Fin r → Axis) (a : Fin k) :
    Sends U V a a (Equiv.refl _) := fun _ => ⟨rfl,rfl⟩

private theorem Sends.row_eq (hg : Sends U V a b g) (i j : Axis) :
    row U V (g i) (g j) b = row U V i j a := by
  unfold row
  congr 1
  funext t
  simp only [(hg t).1,(hg t).2,g.injective.eq_iff]

/-- Two copies cannot exchange the endpoints of an occupied edge. -/
private theorem Sends.no_swap (asy : ∀ t s, U t = V s → V t ≠ U s)
    (hg : Sends U V a b g) (hh : Sends U V a c h)
    (hi : g i = h j) (hj : g j = h i) : row U V i j a = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨t,ht⟩ := count_pos.mp hp
  apply asy (b,t) (c,t)
  · rw [(hg t).1,(hh t).2]
    rcases ht with ht | ht
    · rw [ht.1,ht.2,hi]
    · rw [ht.1,ht.2,hj]
  · rw [(hg t).2,(hh t).1]
    rcases ht with ht | ht
    · rw [ht.1,ht.2,hj]
    · rw [ht.1,ht.2,hi]

/-- A copy using the missing pair must move the third axis. -/
private theorem Sends.moves (ne : ∀ t, U t ≠ V t) (hil : i ≠ l) (hjl : j ≠ l)
    (hall : ∀ x : Axis, x = i ∨ x = j ∨ x = l)
    (hm : row U V i j a = 0) (hh : Sends U V a c h) (hc : 0 < row U V i j c) :
    h l ≠ l := by
  intro hl
  obtain ⟨t,ht⟩ := count_pos.mp hc
  have hu : U (a,t) ≠ l := by
    intro hu
    rw [(hh t).1,hu,hl] at ht
    exact ht.elim (fun h => hil h.1.symm) (fun h => hjl h.1.symm)
  have hv : V (a,t) ≠ l := by
    intro hv
    rw [(hh t).2,hv,hl] at ht
    exact ht.elim (fun h => hjl h.2.symm) (fun h => hil h.2.symm)
  apply Nat.ne_of_gt (show 0 < row U V i j a from count_pos.mpr ⟨t,?_⟩) hm
  have h₁ := hall (U (a,t))
  have h₂ := hall (V (a,t))
  have h₃ := ne (a,t)
  grind only

/-- If one copy exchanges i and j, another copy which moves l forces
one of the two remaining counts to vanish. This covers stars and paths
without a separate enumeration of the arrow orientations. -/
private theorem Sends.exchange (asy : ∀ t s, U t = V s → V t ≠ U s)
    (hall : ∀ x : Axis, x = i ∨ x = j ∨ x = l)
    (hg : Sends U V a b g) (hi : g i = j) (hj : g j = i) (hl : g l = l)
    (hh : Sends U V a c h) (hm : h l ≠ l) :
    row U V i l a = 0 ∨ row U V j l a = 0 := by
  have hpre : h i = l ∨ h j = l := by
    rcases hall (h.symm l) with he | he | he
    · exact Or.inl ((h.symm_apply_eq.mp he).symm)
    · exact Or.inr ((h.symm_apply_eq.mp he).symm)
    · exact (hm (h.symm_apply_eq.mp he).symm).elim
  rcases hall (h l) with h'|h'|h'
  · rcases hpre with he | he
    · exact Or.inl (hh.no_swap asy (Sends.id U V a) he h')
    · exact Or.inr (hh.no_swap asy hg (he.trans hl.symm) (h'.trans hj.symm))
  · rcases hpre with he | he
    · exact Or.inl (hh.no_swap asy hg (he.trans hl.symm) (h'.trans hi.symm))
    · exact Or.inr (hh.no_swap asy (Sends.id U V a) he h')
  · exact (hm h').elim

private theorem Sends.rotated (asy : ∀ t s, U t = V s → V t ≠ U s)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hall : ∀ x : Axis, x = i ∨ x = j ∨ x = l)
    (hm : row U V i j a = 0) (hg : Sends U V a b g) (hh : Sends U V a c h) (hmove : h l ≠ l) :
    Rotated (row U V i l a) (row U V j l a)
      (row U V i l b) (row U V j l b) (row U V i j b) := by
  have h₁ := hg.row_eq i l
  have h₂ := hg.row_eq j l
  have h₃ := (hg.row_eq i j).trans hm
  rcases permutations hij hil hjl hall g with ⟨hi,hj,hl⟩ | ⟨hi,hj,hl⟩ | ⟨hi,hj,hl⟩ |
    ⟨hi,hj,hl⟩ | ⟨hi,hj,hl⟩ | ⟨hi,hj,hl⟩
  all_goals
    rw [hi,hl] at h₁
    rw [hj,hl] at h₂
    rw [hi,hj] at h₃
  · exact Or.inl ⟨h₁,h₂,h₃⟩
  · rw [row_symm] at h₁ h₂
    exact Or.inr (Or.inr ⟨h₂,h₃,h₁⟩)
  · rw [row_symm] at h₁ h₃
    exact Or.inr (Or.inl ⟨h₃,h₁,h₂⟩)
  · have hx : row U V i l a = 0 := hg.no_swap asy (Sends.id U V a) hi hl
    rw [row_symm] at h₁ h₂ h₃
    exact Or.inr (Or.inl ⟨h₁.trans hx,h₃.trans hx.symm,h₂⟩)
  · have hy : row U V j l a = 0 := hg.no_swap asy (Sends.id U V a) hj hl
    rw [row_symm] at h₂
    exact Or.inr (Or.inr ⟨h₃.trans hy.symm,h₂.trans hy,h₁⟩)
  · rw [row_symm] at h₃
    rcases hg.exchange asy hall hi hj hl hh hmove with hx|hy
    · exact Or.inr (Or.inr ⟨h₂,h₁.trans hx,h₃.trans hx.symm⟩)
    · exact Or.inr (Or.inl ⟨h₂.trans hy,h₁,h₃.trans hy.symm⟩)

/-- Under global consistency of the arrow orientations and equal totals
for the three unordered pairs, a missing pair in a single copy forces
three to divide the number of copies. -/
theorem all_pairs {k r N : ℕ} (hk : 0 < k) (hN : 0 < N) (h3 : ¬ 3 ∣ k)
    (U V : Fin k × Fin r → Fin 3) (ne : ∀ t, U t ≠ V t)
    (asy : ∀ t s, U t = V s → V t ≠ U s)
    (uniform : ∀ i j : Fin 3, i ≠ j → count (fun t =>
      (U t = i ∧ V t = j) ∨ (U t = j ∧ V t = i)) = N)
    (copies : ∀ a b : Fin k, ∃ g : Equiv.Perm (Fin 3), ∀ l : Fin r,
      U (b,l) = g (U (a,l)) ∧ V (b,l) = g (V (a,l))) :
    ∀ (a : Fin k) (i j : Fin 3), i ≠ j → ∃ l : Fin r,
      (U (a,l) = i ∧ V (a,l) = j) ∨ (U (a,l) = j ∧ V (a,l) = i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro a i j hij
  by_contra h
  have hm : row U V i j a = 0 := Nat.eq_zero_of_not_pos (mt count_pos.mp h)
  obtain ⟨l,hil,hjl,hall⟩ := third_axis i j hij
  have sums (u v : Axis) (huv : u ≠ v) : ∑ b, row U V u v b = N :=
    (sum_row U V u v).trans (uniform u v huv)
  obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sums i j hij).trans_ne hN.ne')
  obtain ⟨f,hf⟩ : ∃ f, Sends U V a c f := copies a c
  have hmove := hf.moves ne hil hjl hall hm (Nat.pos_of_ne_zero hc)
  apply h3
  apply three_dvd_rows (x := row U V i l a) (y := row U V j l a)
    hN (sums i l hil) (sums j l hjl) (sums i j hij)
  intro b
  obtain ⟨g,hg⟩ : ∃ g, Sends U V a b g := copies a b
  exact hg.rotated asy hij hil hjl hall hm hf hmove

end Poly.HexArrows
