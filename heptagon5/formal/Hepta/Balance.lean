module
public import Hepta.Views
public import Hepta.Moments

@[expose] public section
noncomputable section
namespace Hepta
open Set Function Complex Filter

/-! Zeroth endpoint moment. Overlaps of cells inside one piece are allowed.
A compact convex body has a first and last point on each supporting line.
We extend the conclusion by a valuation argument, retaining even intersections
with empty interior (which are invisible to transverse probes). -/

private def Balanced (f : ℂ → ℤ) : Prop :=
  HasFiniteSupport f ∧ ∑ᶠ z, f z = 0

private theorem Balanced.plus {f g : ℂ → ℤ} (h : Balanced f) (k : Balanced g) :
    Balanced (fun z => f z + g z) :=
  ⟨h.1.fun_add k.1,by rw [finsum_add_distrib h.1 k.1,h.2,k.2,add_zero]⟩

private theorem Balanced.minus {f g : ℂ → ℤ} (h : Balanced f) (k : Balanced g) :
    Balanced (fun z => f z - g z) :=
  ⟨h.1.fun_sub k.1,by rw [finsum_sub_distrib h.1 k.1,h.2,k.2,sub_zero]⟩

private theorem bal_zero : Balanced (fun _ => 0) := by simp [Balanced,HasFiniteSupport,Function.support]

private theorem bal_ends (a b : ℂ) : Balanced (fun z => bit (z = b) - bit (z = a)) := by
  have hs (x : ℂ) : HasFiniteSupport (fun z => bit (z = x)) := by
    apply (finite_singleton x).subset
    exact fun z hz => show z = x from by_contra fun hn => hz (bit_false hn)
  have e (x : ℂ) : (∑ᶠ z, bit (z = x)) = 1 :=
    (finsum_eq_single _ x fun _ hn => bit_false hn).trans (bit_true rfl)
  exact ⟨(hs b).fun_sub (hs a),by rw [finsum_sub_distrib (hs b) (hs a),e,e,sub_self]⟩

variable {C D : Set ℂ} {d : ℂ}

private theorem bal_bottom (hc : IsCompact C) (hd : d ≠ 0) :
    Balanced (fun z => bottom C z d) := by
  by_cases hn : ∃ z ∈ C, Low C z d
  case neg =>
    have h (z : ℂ) : bottom C z d = 0 := by
      by_contra hh
      have hf := bottom_face hd hh
      exact hn ⟨z,hf.mem,hf.low⟩
    simp_rw [h]; exact bal_zero
  obtain ⟨x,hx,hl⟩ := hn
  let S := C ∩ {z | height d z = height d x}
  have hs : IsCompact S := hc.inter_right (isClosed_eq
    (height d).continuous_of_finiteDimensional continuous_const)
  have hn : S.Nonempty := ⟨x,hx,rfl⟩
  let u := fun z : ℂ => (z/d).re
  have hu : ContinuousOn u S := (show Continuous u by unfold u; fun_prop).continuousOn
  obtain ⟨a,ha,hmin⟩ := hs.exists_isMinOn hn hu
  obtain ⟨b,hb,hmax⟩ := hs.exists_isMaxOn hn hu
  have lin (z : ℂ) (t : ℝ) : u (z + t • d) = u z + t := by
    simp [u,real_smul,add_div,mul_div_cancel_right₀ _ hd]
  have hz' {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
      ∃ t : ℝ, w = z + t • d := (height_eq hd).mp (hw.2.trans hz.2.symm)
  have e (z : ℂ) : bottom C z d = bit (z = b) - bit (z = a) := by
    by_cases hz : z ∈ S
    case neg =>
      have hf : bottom C z d = 0 := by
        by_contra hh
        have F := bottom_face hd hh
        exact hz ⟨F.mem, le_antisymm (F.low x hx) (hl z F.mem)⟩
      rw [hf,bit_false (show z ≠ b from fun h => hz (h ▸ hb)),
          bit_false (show z ≠ a from fun h => hz (h ▸ ha)),sub_self]
    have low : Low C z d := fun y hy => (show height d z = height d x from hz.2) ▸ hl y hy
    have r : Ray C z d ↔ z ≠ b := by
      constructor
      · rintro ⟨_,t,ht,hw⟩ rfl
        have h : u (z + t • d) ≤ u z := hmax ⟨hw,(height_line ..).trans hz.2⟩
        rw [lin] at h; linarith
      · intro h
        obtain ⟨t,he⟩ := hz' hz hb
        have hle : u z ≤ u b := hmax hz
        rw [he,lin] at hle
        have hne : t ≠ 0 := by rintro rfl; exact h (by simpa using he.symm)
        exact ⟨hz.1,t,lt_of_le_of_ne (by linarith) (Ne.symm hne),he ▸ hb.1⟩
    have l : Ray C z (-d) ↔ z ≠ a := by
      constructor
      · rintro ⟨_,t,ht,hw⟩ rfl
        rw [smul_neg,← neg_smul] at hw
        have h : u z ≤ u (z + (-t) • d) := hmin ⟨hw,(height_line ..).trans hz.2⟩
        rw [lin] at h; linarith
      · intro h
        obtain ⟨t,he⟩ := hz' hz ha
        have hle : u a ≤ u z := hmin hz
        rw [he,lin] at hle
        have hne : t ≠ 0 := by rintro rfl; exact h (by simpa using he.symm)
        exact ⟨hz.1,-t,neg_pos.mpr (lt_of_le_of_ne (by linarith) hne),
          by rw [neg_smul,smul_neg,neg_neg,← he]; exact ha.1⟩
    have bn (w : ℂ) : bit (z ≠ w) = 1 - bit (z = w) := by
      by_cases h : z = w <;> simp [bit,h]
    rw [bottom,and_iff_left low,and_iff_left low,l,r,bn,bn]; abel
  simp_rw [e]; exact bal_ends a b

private structure Slice (P : Set ℂ) : Prop where
  compact : IsCompact P
  convex : Convex ℝ P
  inside : ∀ {z d e}, (e/d).im ≠ 0 → Touch P z d e → ∀ᶠ w in probe z d e, w ∈ interior P

private theorem slice_cell (hc : Cell C) : Slice C := by
  refine ⟨?_,hc.body.convex,fun h t => sector_inside hc.body (t.ray hc.body.closed) (t.side h)⟩
  obtain ⟨V,hV,h⟩ := hc.finite
  rw [h]; exact hV.isCompact_convexHull _

private theorem Slice.meet (hc : Slice C) (hd : Slice D) : Slice (C ∩ D) := by
  refine ⟨hc.compact.inter hd.compact, hc.convex.inter hd.convex, ?_⟩
  intro z d e h t
  rw [interior_inter]
  exact (hc.inside h (t.mono fun _ hx => hx.1)).and (hd.inside h (t.mono fun _ hx => hx.2))

private theorem Slice.bal (hc : Slice C) (hd : d ≠ 0) :
    Balanced (fun z => tip C z d) := by
  by_cases h : (interior C).Nonempty
  · have hb : Body C := ⟨hc.convex,hc.compact.isClosed,h⟩
    simp_rw [fun z => tip_body hb z hd]
    exact (bal_bottom hc.compact hd).plus (bal_bottom hc.compact (neg_ne_zero.mpr hd))
  have ht (z v e) (he : (e/v).im ≠ 0) : ¬ Touch C z v e :=
    fun t => h (hc.inside he t).exists
  have hj (z v) (hv : v ≠ 0) : jump C z v = 0 := by
    rw [jump,bit_false (ht _ _ _ (left_ne hv)),bit_false (ht _ _ _ (right_ne hv)),sub_self]
  simp_rw [tip,fun z => hj z _ hd,fun z => hj z _ (neg_ne_zero.mpr hd),add_zero,neg_zero]
  exact bal_zero

private theorem bal_union (hc : Slice C) (hd : d ≠ 0)
    (hD : Balanced (fun z => tip D z d)) (hi : Balanced (fun z => tip (D ∩ C) z d)) :
    Balanced (fun z => tip (C ∪ D) z d) := by
  have b (z v e) (he : (e/v).im ≠ 0) :
      bit (Touch (C ∪ D) z v e) =
      bit (Touch C z v e) + bit (Touch D z v e) - bit (Touch (D ∩ C) z v e) := by
    have hu : Touch (C ∪ D) z v e ↔ Touch C z v e ∨ Touch D z v e := frequently_or_distrib
    have hm : Touch (D ∩ C) z v e ↔ Touch D z v e ∧ Touch C z v e :=
      ⟨fun h => ⟨h.mono fun _ hx => hx.1, h.mono fun _ hx => hx.2⟩,
       fun h => h.1.and_eventually ((hc.inside he h.2).mono fun _ hx => interior_subset hx)⟩
    rw [hu,hm]
    by_cases h₁ : Touch C z v e <;> by_cases h₂ : Touch D z v e <;> simp [h₁,h₂,bit]
  have j (z v) (hv : v ≠ 0) :
      jump (C ∪ D) z v = jump C z v + jump D z v - jump (D ∩ C) z v := by
    simp only [jump,b _ _ _ (left_ne hv),b _ _ _ (right_ne hv)]; abel
  have t (z) : tip (C ∪ D) z d = tip C z d + tip D z d - tip (D ∩ C) z d := by
    simp only [tip,j z _ hd,j z _ (neg_ne_zero.mpr hd)]; abel
  simp_rw [t]; exact ((hc.bal hd).plus hD).minus hi

private theorem bal_empty (d : ℂ) : Balanced (fun z => tip ∅ z d) := by
  have t (z v e) : ¬ Touch ∅ z v e := fun h => h.exists.choose_spec
  simp only [tip,jump,bit_false (t _ _ _),sub_self,add_zero,neg_zero]; exact bal_zero

theorem Region.tip_total (hp : Region C) (hd : d ≠ 0) : ∑ᶠ z, tip C z d = 0 := by
  obtain ⟨K,hK,hc,rfl⟩ := hp
  suffices Balanced (fun z => tip (⋃₀ K) z d) ∧
      ∀ D, Slice D → Balanced (fun z => tip (⋃₀ K ∩ D) z d) from this.1.2
  induction K, hK using Set.Finite.induction_on with
  | empty => simp only [sUnion_empty,empty_inter]; exact ⟨bal_empty _,fun _ _ => bal_empty _⟩
  | @insert C S _ _ ih =>
    have hs := slice_cell (hc C (mem_insert ..))
    obtain ⟨a,b⟩ := ih (fun _ h => hc _ (mem_insert_of_mem _ h))
    rw [sUnion_insert]
    refine ⟨bal_union hs hd a (b _ hs), fun D hD => ?_⟩
    rw [union_inter_distrib_right]
    apply bal_union (hs.meet hD) hd (b _ hD)
    rw [inter_assoc,inter_left_comm D C D,inter_self]
    exact b _ (hs.meet hD)

end Hepta
