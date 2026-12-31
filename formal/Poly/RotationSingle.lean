module

public import Poly.RotationSingleSide

@[expose] public section

/-! Exclude a single owner at each corner. The total of the two endpoint
records forces exactly two aligned copies. Equal handedness is impossible
on a side, and two successive sides with alternating hands would yield
a finite record whose sum with a positive translate is a singleton. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Function

variable {n k : ℕ} {D : Dissection n k} {c a : ℂ} {w : ℝ}

theorem no_two_translate {f : ℝ → ℤ} (hf : HasFiniteSupport f) {d : ℝ} (hd : 0 < d)
    {z : ℤ} (hz : z ≠ 0) (a : ℝ) (he : ∀ x, f x + f (x-d) = z * bit (x = a)) : False := by
  have hne : (support f).Nonempty := by
    by_contra h
    have he' (x : ℝ) : f x = 0 := by_contra fun h' => h ⟨x,h'⟩
    exact hz (by simpa [he'] using (he a).symm)
  obtain ⟨x,hx,hmin⟩ := exists_min_image (support f) id hf hne
  obtain ⟨y,hy,hmax⟩ := exists_max_image (support f) id hf hne
  have ha : x = a := by
    by_contra h
    have h0 : f (x-d) = 0 := by_contra fun h' => (sub_lt_self x hd).not_ge (hmin _ h')
    exact hx (by simpa [bit_false h,h0] using he x)
  have hb : y+d = a := by
    by_contra h
    have h0 : f (y+d) = 0 := by_contra fun h' => (lt_add_of_pos_right y hd).not_ge (hmax _ h')
    exact hy (by simpa [bit_false h,h0] using he (y+d))
  exact (lt_add_of_pos_right y hd).not_ge (hb.trans ha.symm ▸ (hmin y hy : x ≤ y))

namespace Views
variable (V : Views D c w)

private def total (s b : Bool) := ∑ᶠ x : ℝ, profile n w V.tile s b x

private theorem sum_total (hn : 5 ≤ n) (hs : Single D 1) (ha : a ∈ crown n 1) (b : Bool) :
    (∑ i ∈ V.along a, V.total (V.rev i) b) = if b then -1 else 1 := by
  have h (i : Fin k) : V.total (V.rev i) b =
      ∑ᶠ x : ℝ, profile n w V.tile (V.rev i) b (x-V.start a i) :=
    (finsum_comp_equiv (Equiv.subRight (V.start a i))
      (f := profile n w V.tile (V.rev i) b)).symm
  simp_rw [h]
  have hf (i : Fin k) : HasFiniteSupport (fun x : ℝ =>
      profile n w V.tile (V.rev i) b (x-V.start a i)) := by
    have he := HasFiniteSupport.comp_of_injective (Equiv.subRight (V.start a i)).injective
      (profile_finite hn V.pos V.tile_region (V.rev i) b)
    exact he
  rw [sum_finsum_comm _ _ (fun i _ => hf i)]
  simp_rw [V.single_side hn hs ha]
  cases b
  · rw [finsum_eq_single _ 0 (fun x hx => by simp [ends,bit_false hx])]
    simp [ends]
  · rw [finsum_eq_single _ 1 (fun x hx => by simp [ends,bit_false hx])]
    simp [ends]

private theorem total_mirror (hn : 5 ≤ n) (s : Bool) :
    V.total s false = -V.total (!s) true := by
  unfold total
  simp_rw [profile_mirror (by omega : 0 < n) V.pos V.tile_symmetric]
  rw [finsum_neg_distrib]
  exact congrArg Neg.neg (finsum_comp_equiv (Equiv.subLeft w)
    (f := profile n w V.tile (!s) true))

private theorem single_card (hn : 5 ≤ n) (hs : Single D 1) (ha : a ∈ crown n 1) :
    (V.along a).card ≤ 2 := by
  have he (s) : V.total s false - V.total s true = -V.total false true - V.total true true := by
    rw [V.total_mirror hn]
    cases s <;> simp
    ring
  have h := congrArg₂ (· - ·) (V.sum_total hn hs ha false) (V.sum_total hn hs ha true)
  rw [← Finset.sum_sub_distrib] at h
  simp_rw [he] at h
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have hc : ((V.along a).card:ℤ) ∣ 2 := ⟨_,by simpa using h.symm⟩
  have hb := Int.le_of_dvd (by decide : (0:ℤ) < 2) hc
  exact_mod_cast hb

private theorem pair (hn : 5 ≤ n) (hs : Single D 1) (ha : a ∈ crown n 1)
    (hk : 3 ≤ k) {i j : Fin k} (hi : a ∈ D.part i) (hj : a*root n ∈ D.part j) (x : ℝ) :
    profile n w V.tile (V.rev i) true x + profile n w V.tile (V.rev j) true (x-(1-w)) =
      -bit (x = 1) := by
  obtain ⟨hi',h₁⟩ := V.on_left hn ha hi
  obtain ⟨hj',h₂⟩ := V.on_right hn ha hj
  have hne : i ≠ j := by
    rintro rfl
    linarith [V.lt_one hk]
  have hsub : ({i,j} : Finset (Fin k)) ⊆ V.along a := by
    simp [Finset.insert_subset_iff,hi',hj']
  have he := Finset.eq_of_subset_of_card_le hsub
    ((V.single_card hn hs ha).trans_eq (Finset.card_pair hne).symm)
  have h := V.single_side hn hs ha true x
  rwa [← he,Finset.sum_pair hne,h₁,h₂,sub_zero] at h

include V

theorem no_single (hn : 5 ≤ n) (hk : 3 ≤ k) (hs : Single D 1) : False := by
  have h₁ : (1:ℂ) ∈ crown n 1 := rfl
  have h₂ := next_mem h₁ (by omega)
  have h₃ := next_mem h₂ (by omega)
  obtain ⟨i,hi⟩ := D.covered (subset_convexHull ℝ _ h₁)
  obtain ⟨j,hj⟩ := D.covered (subset_convexHull ℝ _ h₂)
  obtain ⟨l,hl⟩ := D.covered (subset_convexHull ℝ _ h₃)
  let f := profile n w V.tile (V.rev i) true
  let g := profile n w V.tile (V.rev j) true
  have hf : HasFiniteSupport f := profile_finite hn V.pos V.tile_region _ _
  have hg : HasFiniteSupport g := profile_finite hn V.pos V.tile_region _ _
  have hd := sub_pos.mpr (V.lt_one hk)
  have he := V.pair hn hs h₁ hk hi hj
  have he' := V.pair hn hs h₂ hk hj hl
  by_cases hij : V.rev i = V.rev j
  · apply no_two_translate hg hd (show (-1:ℤ) ≠ 0 by decide) 1
    intro x
    simpa only [hij,neg_one_mul] using he x
  by_cases hjl : V.rev j = V.rev l
  · apply no_two_translate hg hd (show (-1:ℤ) ≠ 0 by decide) 1
    intro x
    simpa only [← hjl,neg_one_mul] using he' x
  have hil : V.rev l = V.rev i :=
    (show ∀ a b c : Bool, a ≠ b → b ≠ c → c = a by decide) _ _ _ hij hjl
  apply no_two_translate (hf.add hg) hd (show (-2:ℤ) ≠ 0 by decide) 1
  intro x
  have hx := he' x
  rw [hil] at hx
  dsimp only [Pi.add_apply,f,g]
  linarith only [hx,he x]

/-- Every outer corner is occupied by two copies, with the same hull. -/
theorem double (hn : 5 ≤ n) (hk : 3 ≤ k) : ∀ v ∈ crown n 1, Double D v := by
  rcases V.multiplicity with h | h
  · exact (V.no_single hn hk (h _ rfl)).elim
  exact h

end Views

/-- A full cyclic symmetry requires at least two copies for each vertex. -/
theorem two_sides_le (D : Dissection n k) (hn : 5 ≤ n) (hk : 3 ≤ k)
    (h : Symmetric n c D.P) : 2*n ≤ k := by
  obtain ⟨w,H⟩ := configuration D (by omega) h
  obtain ⟨V⟩ := H.views
  exact H.double_bound hk (V.double hn hk)

theorem order_lt_of_lt_twice (D : Dissection n k) (hn : 5 ≤ n) (hk : 3 ≤ k)
    (hkn : k < 2*n) {m : ℕ} (h : Symmetric m c D.P) : m < n := by
  refine (order_le D (by omega) h).lt_of_ne ?_
  rintro rfl
  exact hkn.not_ge (two_sides_le D hn hk h)

end Poly.Rotation
