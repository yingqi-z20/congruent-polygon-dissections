module

public import Poly.SectorLiftVertex

@[expose] public section

/-!
Dihedral orbit counts for the sector model.  The orbit can be sampled
in the interior of a patch of any prescribed move. Thus a prescribed
translation has positive coefficient in some orbit count. In particular
the two-translation obstruction of `even6/sector16`, §3, follows from
one count.
-/
noncomputable section
namespace Poly.Lift
open Set Hepta
open scoped Classical
variable {ι : Type*} {d : ℕ} {T : Template} {A : ι → Move} {u v : ι}

private theorem thick_label [Finite ι] (hd : 2 ≤ d) (hl : Legal T A)
    (ht : Tiles d T A) : ∃ l, (interior (T.E l)).Nonempty := by
  have h : (interior triangle).Nonempty := by
    refine ⟨(1/3,1/3),?_⟩
    rw [triangle,sec_ref_interior]
    norm_num
  obtain ⟨p,hc,hp⟩ := (clean_dense T A).exists_mem_open isOpen_interior h
  obtain ⟨⟨i,l⟩,_,hx⟩ := (balanced_of_tiles hd hl ht 0 p hp hc).exists
  have hx' := hc i l hx
  rw [patch,← (coords _ _).image_interior] at hx'
  obtain ⟨x,hx',_⟩ := hx'
  exact ⟨l,x,hx'⟩

/-- Both coordinates cannot exceed the reference height remaining
after the translation span is removed. In particular that remaining
height is at least half the circumradius. -/
theorem shift_span_le_half [Finite ι] (hd : 2 ≤ d) (hl : Legal T A)
    (ht : Tiles d T A) (u v : ι) : (A v).shift - (A u).shift ≤ 1/2 := by
  by_contra! h
  let w := (A v).shift - (A u).shift
  let U := interior triangle ∩ {p : Point | 1-w < p.1 ∧ 1-w < p.2}
  have ho : IsOpen U := isOpen_interior.inter
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd))
  have he : U.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := exists_between (show max 0 (1-w) < (1:ℝ)/2 from
      max_lt (by norm_num) (by unfold w; linarith))
    refine ⟨(x,x),?_,(max_lt_iff.mp hx).2,(max_lt_iff.mp hx).2⟩
    rw [triangle,sec_ref_interior]
    exact ⟨(max_lt_iff.mp hx).1,(max_lt_iff.mp hx).1,by dsimp; linarith⟩
  obtain ⟨p,hc,hp,h₁,h₂⟩ := (clean_dense T A).exists_mem_open ho he
  obtain ⟨⟨i,s,t⟩,_,q,hq,hp'⟩ := (balanced_of_tiles hd hl ht 0 p hp hc).exists
  have hu := (legal_iff T A).mp hl u _ _ hq
  have hv := (legal_iff T A).mp hl v _ _ hq
  have hq' : q.2 ≤ 1-w := by
    unfold w
    cases s <;> simp [offset] at hu hv <;> linarith
  rw [coords_apply] at hp'
  split at hp'
  · exact hq'.not_gt (h₂.trans_eq (congrArg Prod.snd hp').symm)
  · exact hq'.not_gt (h₁.trans_eq (congrArg Prod.fst hp').symm)

theorem shift_span_lt_one [Finite ι] (hd : 2 ≤ d) (hl : Legal T A)
    (ht : Tiles d T A) (u v : ι) : (A v).shift - (A u).shift < 1 :=
  (shift_span_le_half hd hl ht u v).trans_lt (by norm_num)

private theorem sample_for [Finite ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (u : ι) : ∃ p, (∃ l, p ∈ patch T (A u) l) ∧
      ∀ b, sample p b ∈ interior triangle ∧ Clean T A (sample p b) := by
  obtain ⟨l,he⟩ := thick_label hd hl ht
  have ho : (interior (patch T (A u) l)).Nonempty := by
    rw [patch,← (coords _ _).image_interior]
    exact he.image _
  have hc := clean_dense T A
  obtain ⟨p,⟨h₀,h₁⟩,hp⟩ := (hc.inter_of_isOpen_left
    (hc.preimage (Homeomorph.prodComm ℝ ℝ).isOpenMap) (clean_open T A)).exists_mem_open
    isOpen_interior ho
  have hs := interior_mono (hl u l) hp
  refine ⟨p,⟨l,interior_subset hp⟩,?_⟩
  rintro (_|_)
  · exact ⟨hs,h₀⟩
  · refine ⟨?_,h₁⟩
    rw [triangle, sec_ref_interior] at hs ⊢
    exact ⟨hs.2.1,hs.1,by change p.2 + p.1 < 1; rw [add_comm]; exact hs.2.2⟩

private theorem one_sample_count [Fintype ι] (hd : 2 ≤ d) (hb : Balanced d T A)
    {p : Point} (hp : p ∈ interior triangle) (hc : Clean T A p) :
    (∑ i, ∑ l, if p ∈ patch T (A i) l then 1 else 0) = 2*d := by
  let H (q : ι × Label) := p ∈ patch T (A q.1) q.2
  let F (q : {q // H q}) : Fin (2*d) :=
    ⟨slot d (A q.val.1) q.val.2 % (2*d),Nat.mod_lt _ (by omega)⟩
  have hf : Function.Bijective F := by
    constructor
    · intro q r he
      exact Subtype.ext ((hb (F r).val _ hp hc).unique
        ⟨by rw [← he]; exact (Nat.mod_modEq ..).symm,q.property⟩
        ⟨(Nat.mod_modEq ..).symm,r.property⟩)
    · intro i
      obtain ⟨q,hq,hx⟩ := (hb i.val _ hp hc).exists
      refine ⟨⟨q,hx⟩,Fin.ext ?_⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] at hq
      exact hq
  have := Fintype.card_congr (Equiv.ofBijective F hf)
  simpa only [Fintype.card_subtype,Fintype.card_fin,Finset.card_filter,
    Fintype.sum_prod_type,H] using this

private def countAt (T : Template) (p : Point) (s : ℝ) (l : Label) : ℕ :=
  let t := if l.1 then -s else s
  (if (p.1 - t,p.2) ∈ T.E l then 1 else 0) + (if (p.2 - t,p.1) ∈ T.E l then 1 else 0)

private theorem countAt_eq (T : Template) (p : Point) (m : Move) (l : Label) :
    countAt T p m.shift l =
      (if sample p false ∈ patch T m l then 1 else 0) +
      (if sample p true ∈ patch T m l then 1 else 0) := by
  cases h : swapped m l <;> simp [sample_mem_iff,h,offset,countAt,add_comm]

/-- One coefficient per translation value. We may require any one of
the occurring translations to contribute positively. -/
theorem orbit_count_bounded [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (u : ι) : ∃ c : ℝ → ℕ, 0 < c (A u).shift ∧ (∀ s, c s ≤ 8) ∧
      (∑ i, c (A i).shift) = 2*(2*d) := by
  obtain ⟨p,⟨l,hp⟩,hs⟩ := sample_for hd hl ht u
  refine ⟨fun s => ∑ l, countAt T p s l,?_,?_,?_⟩
  · have hc : 0 < countAt T p (A u).shift l := by
      rw [countAt_eq,ite_eq_left (show sample p false ∈ patch T (A u) l from hp)]
      omega
    exact hc.trans_le (Finset.single_le_sum (f := countAt T p (A u).shift)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro s
    have h (l : Label) : countAt T p s l ≤ 2 := by dsimp only [countAt]; split_ifs <;> omega
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun l _ => h l)
    simpa [Label] using hh
  · have h b := one_sample_count hd (balanced_of_tiles hd hl ht) (hs b).1 (hs b).2
    simp_rw [countAt_eq,Finset.sum_add_distrib]
    rw [h false,h true,two_mul (2*d)]

theorem orbit_count [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (u : ι) : ∃ c : ℝ → ℕ, 0 < c (A u).shift ∧ (∑ i, c (A i).shift) = 2*(2*d) := by
  obtain ⟨c,hc,_,h⟩ := orbit_count_bounded hd hl ht u
  exact ⟨c,hc,h⟩

/-- If there is only one translation, the piece count divides twice
the number of sides. This includes the zero-translation case. -/
theorem equal_shift_dvd [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (u : ι) (he : ∀ i, (A i).shift = (A u).shift) : Fintype.card ι ∣ 2*(2*d) := by
  obtain ⟨c,_,hc⟩ := orbit_count hd hl ht u
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => congrArg c (he i))
  refine ⟨c (A u).shift,?_⟩
  simpa using hc.symm.trans h

theorem two_shift_count [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    {s t : ℝ} (hne : s ≠ t) (he : ∀ i, (A i).shift = s ∨ (A i).shift = t)
    (hp : 0 < multiplicity A t) :
    ∃ a b : ℕ, 0 < b ∧ multiplicity A s * a + multiplicity A t * b = 2*(2*d) := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
  obtain ⟨c,hc,hs⟩ := orbit_count hd hl ht j
  rw [(Finset.mem_filter.mp hj).2] at hc
  refine ⟨c s,c t,hc,?_⟩
  have h (i) : c (A i).shift =
      (if (A i).shift = s then c s else 0) + (if (A i).shift = t then c t else 0) := by
    rcases he i with hi | hi <;> simp [hi,hne,hne.symm]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_filter] at hs
  simpa [multiplicity] using hs

/-- Order ten, sixteen pieces. One shift cannot occur ten times and
another six times. -/
theorem decagon_no_ten_six [Fintype ι] (hl : Legal T A) (ht : Tiles 5 T A)
    (hk : Fintype.card ι = 16) {s t : ℝ} (hs : multiplicity A s = 10)
    (ht' : multiplicity A t = 6) : False := by
  have hne : s ≠ t := by
    rintro rfl
    omega
  have h : ∀ i, (A i).shift = s ∨ (A i).shift = t := by
    have hc : (Finset.univ.filter fun i => (A i).shift = s) ∪
        (Finset.univ.filter fun i => (A i).shift = t) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint,Finset.card_univ,hk]
      · change 16 ≤ multiplicity A s + multiplicity A t
        omega
      · exact Finset.disjoint_left.mpr fun _ hi hj =>
          hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    intro i
    have hi := Finset.mem_univ i
    rw [← hc] at hi
    simpa using hi
  obtain ⟨a,b,hb,he⟩ := two_shift_count (by decide : 2 ≤ 5) hl ht hne h (by omega)
  rw [hs,ht'] at he
  omega

end Poly.Lift
