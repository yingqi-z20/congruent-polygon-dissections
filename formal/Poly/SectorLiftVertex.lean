module

public import Poly.SectorLift

@[expose] public section

/-!
Endpoint counting in the sector model. A generic point is chosen near
one end of the reference edge, simultaneously avoiding the boundaries
for the point and its coordinate swap. No area argument is needed.
-/
noncomputable section
namespace Poly.Lift
open Set Hepta
open scoped Classical

variable {ι : Type*} {d : ℕ} {T : Template} {A : ι → Move} {u v : ι}

/-- The motions with minimum and maximum translation. -/
structure Extremes (A : ι → Move) (u v : ι) : Prop where
  lo : ∀ i, (A u).shift ≤ (A i).shift
  hi : ∀ i, (A i).shift ≤ (A v).shift
  lt : (A u).shift < (A v).shift

def multiplicity [Fintype ι] (A : ι → Move) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => (A i).shift = t).card

private def endIndex (u v : ι) (b : Bool) : ι := if b then u else v

private def Near (A : ι → Move) (u v : ι) (p : Point) : Prop :=
  ∀ i l, (A i).shift ≠ (A (endIndex u v l.1)).shift →
    1 - p.1 < offset (A (endIndex u v l.1)) l - offset (A i) l

theorem clean_open [Finite ι] (T : Template) (A : ι → Move) :
    IsOpen {p | Clean T A p} := by
  have h : {p | Clean T A p} =
      ⋂ i, ⋂ l, ((patch T (A i) l)ᶜ ∪ interior (patch T (A i) l)) := by
    ext p
    simp only [Clean, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
    (patch_closed T _ _).isOpen_compl.union isOpen_interior

def sample (p : Point) (b : Bool) : Point := if b then p.swap else p

private theorem near_exists [Finite ι] (T : Template) (h : Extremes A u v) :
    ∃ p, Near A u v p ∧ ∀ b : Bool,
      sample p b ∈ interior triangle ∧ Clean T A (sample p b) := by
  let gap (q : ι × Label) :=
    if (A q.1).shift = (A (endIndex u v q.2.1)).shift then (1:ℝ)
    else offset (A (endIndex u v q.2.1)) q.2 - offset (A q.1) q.2
  have hg (q) : 0 < gap q := by
    rcases q with ⟨i,s,t⟩
    cases s <;> simp only [gap, offset, endIndex, Bool.false_eq_true, ite_false, ite_true]
    · split
      · exact zero_lt_one
      · rename_i hi
        exact sub_pos.mpr ((h.hi i).lt_of_ne hi)
    · split
      · exact zero_lt_one
      · rename_i hi
        exact sub_pos.mpr (neg_lt_neg ((h.lo i).lt_of_ne (Ne.symm hi)))
  obtain ⟨q,_,hm⟩ := exists_min_image Set.univ gap (finite_univ)
    ⟨(u,false,false),mem_univ _⟩
  have he : 0 < gap q := hg q
  have hu : gap q ≤ 1 := by
    have := hm (v,false,false) (mem_univ _)
    simpa [gap,endIndex] using this
  let U := interior triangle ∩ {p : Point | 1 - p.1 < gap q}
  have hU : IsOpen U := isOpen_interior.inter (isOpen_lt (by fun_prop) continuous_const)
  have hne : U.Nonempty := by
    refine ⟨(1-gap q/2,gap q/4), ?_, ?_⟩
    · rw [triangle, sec_ref_interior]
      dsimp
      exact ⟨by linarith, by linarith, by linarith⟩
    · change 1 - (1 - gap q/2) < gap q
      linarith
  have hs := clean_dense T A
  obtain ⟨p,⟨hp,hp'⟩,hi,hi'⟩ := (hs.inter_of_isOpen_left
    (hs.preimage (Homeomorph.prodComm ℝ ℝ).isOpenMap) (clean_open T A)).exists_mem_open hU hne
  refine ⟨p,?_,?_⟩
  · intro i l hh
    have hg' := hm (i,l) (mem_univ _)
    simp only [gap, ite_eq_right hh] at hg'
    exact lt_of_lt_of_le hi' hg'
  · rintro (_|_)
    · exact ⟨hi,hp⟩
    · refine ⟨?_,hp'⟩
      rw [triangle, sec_ref_interior] at hi ⊢
      exact ⟨hi.2.1,hi.1,by change p.2 + p.1 < 1; rw [add_comm]; exact hi.2.2⟩

def swapped (m : Move) (l : Label) : Bool := decide (m.flip ≠ l.2)

theorem sample_mem_iff (T : Template) (m : Move) (l : Label) (p : Point) (b : Bool) :
    sample p b ∈ patch T m l ↔
      if b = swapped m l then (p.1 - offset m l,p.2) ∈ T.E l
      else (p.2 - offset m l,p.1) ∈ T.E l := by
  let x : Point := if b = swapped m l then (p.1 - offset m l,p.2) else (p.2 - offset m l,p.1)
  have he : coords m l x = sample p b := by
    by_cases h : m.flip = l.2 <;> cases b <;> simp [coords_apply,x,swapped,sample,h,Prod.swap]
  rw [← he, patch, (coords m l).injective.mem_set_image]
  dsimp only [x]
  split <;> rfl

private theorem swapped_impossible (h : Extremes A u v) (hl : Legal T A)
    {p : Point} (hn : Near A u v p) (j : ι) (l : Label) :
    (p.2 - offset (A j) l,p.1) ∉ T.E l := by
  intro e
  have hu := (legal_iff T A).mp hl u l _ e
  have hv := (legal_iff T A).mp hl v l _ e
  have hw := hn u (false,false) h.lt.ne
  rcases l with ⟨s,t⟩
  cases s <;> simp [offset,endIndex] at hu hv hw <;> linarith

private theorem terminal_forced (hl : Legal T A) {p : Point} (hn : Near A u v p)
    (hp : p ∈ interior triangle) (j : ι) (l : Label)
    (h : (p.1 - offset (A j) l,p.2) ∈ T.E l) :
    (A j).shift = (A (endIndex u v l.1)).shift := by
  by_contra hne
  have h₁ := hn j l hne
  have h₂ := ((legal_iff T A).mp hl (endIndex u v l.1) l _ h).2
  change p.1 - offset (A j) l + offset (A (endIndex u v l.1)) l + p.2 ≤ 1 at h₂
  have h₃ : 0 ≤ p.2 := (show p ∈ triangle from interior_subset hp).2.1
  linarith

private def Enabled (T : Template) (A : ι → Move) (u v : ι) (p : Point) (l : Label) : Prop :=
  (p.1 - offset (A (endIndex u v l.1)) l,p.2) ∈ T.E l

private def Active (T : Template) (A : ι → Move) (u v : ι) (p : Point)
    (q : ι × Label) : Prop :=
  (A q.1).shift = (A (endIndex u v q.2.1)).shift ∧ Enabled T A u v p q.2

private def target (hd : 2 ≤ d) (A : ι → Move) (q : ι × Label) : Fin (2*d) × Bool :=
  (⟨slot d (A q.1) q.2 % (2*d),Nat.mod_lt _ (by omega)⟩,swapped (A q.1) q.2)

private theorem near_hit_iff (hd : 2 ≤ d) (h : Extremes A u v) (hl : Legal T A)
    {p : Point} (hn : Near A u v p) (hp : p ∈ interior triangle)
    (q : ι × Label) (w : Fin (2*d) × Bool) :
    Hit d T A w.1.val (sample p w.2) q ↔ target hd A q = w ∧ Active T A u v p q := by
  have hc : slot d (A q.1) q.2 ≡ w.1.val [MOD 2*d] ↔ (target hd A q).1 = w.1 := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt w.1.isLt, Fin.ext_iff]
    rfl
  rw [Hit, hc, sample_mem_iff, Active, Enabled, Prod.ext_iff]
  change _ ↔ ((_ = _) ∧ swapped (A q.1) q.2 = w.2) ∧ _
  split
  · rename_i he
    constructor
    · rintro ⟨he',hm⟩
      have ht := terminal_forced hl hn hp q.1 q.2 hm
      refine ⟨⟨he',he.symm⟩,ht,?_⟩
      simpa only [offset,ht] using hm
    · rintro ⟨⟨he',-⟩,ht,hm⟩
      exact ⟨he',by simpa only [offset,ht] using hm⟩
  · rename_i he
    exact iff_of_false (fun e => swapped_impossible h hl hn _ _ e.2)
      (fun e => he e.1.2.symm)

private theorem active_count [Fintype ι] (hd : 2 ≤ d) (h : Extremes A u v) (hl : Legal T A)
    (hb : Balanced d T A) {p : Point} (hn : Near A u v p)
    (hp : ∀ b : Bool, sample p b ∈ interior triangle ∧ Clean T A (sample p b)) :
    (Finset.univ.filter (Active T A u v p)).card = 2*(2*d) := by
  let F := fun q : {q // Active T A u v p q} => target hd A q.val
  have hf : Function.Bijective F := by
    have he (w : Fin (2*d) × Bool) :
        ∃! q, target hd A q = w ∧ Active T A u v p q := by
      simp_rw [← near_hit_iff hd h hl hn (show p ∈ interior triangle from (hp false).1)]
      exact hb _ _ (hp w.2).1 (hp w.2).2
    constructor
    · intro q q' e
      exact Subtype.ext ((he (F q')).unique ⟨e,q.property⟩ ⟨rfl,q'.property⟩)
    · intro w
      obtain ⟨q,hq,hq'⟩ := (he w).exists
      exact ⟨⟨q,hq'⟩,hq⟩
  have := Fintype.card_congr (Equiv.ofBijective F hf)
  simpa only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    mul_comm (2*d)] using this

private def coeff (T : Template) (A : ι → Move) (u v : ι) (p : Point) (s : Bool) :=
  (Finset.univ.filter fun b : Bool => Enabled T A u v p (s,b)).card

private theorem count_by_end [Fintype ι] (T : Template) (A : ι → Move) (u v : ι) (p : Point) :
    (Finset.univ.filter (Active T A u v p)).card =
      coeff T A u v p true * multiplicity A (A u).shift +
      coeff T A u v p false * multiplicity A (A v).shift := by
  have hc (l : Label) :
      (∑ j, if Active T A u v p (j,l) then 1 else 0) =
      (if Enabled T A u v p l then 1 else 0) *
        multiplicity A (A (endIndex u v l.1)).shift := by
    by_cases he : Enabled T A u v p l <;> simp [Active,he,multiplicity]
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hc, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [coeff, Finset.card_filter, Fintype.sum_bool, endIndex, add_mul, ite_true, Bool.false_eq_true, ite_false]

/-- If the translations are not all equal, only the two extreme
translations contribute to the vertex count. -/
theorem vertex_count [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (h : Extremes A u v) :
    ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ 2*(2*d) =
      a * multiplicity A (A u).shift + b * multiplicity A (A v).shift := by
  obtain ⟨p,hn,hp⟩ := near_exists T h
  have hc := active_count hd h hl (balanced_of_tiles hd hl ht) hn hp
  rw [count_by_end] at hc
  refine ⟨_,_,?_,?_,hc.symm⟩ <;>
    exact (Finset.card_le_univ _).trans_eq Fintype.card_bool

theorem pieces_ge_sides [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (h : Extremes A u v) : 2*d ≤ Fintype.card ι := by
  obtain ⟨a,b,ha,hb,he⟩ := vertex_count hd hl ht h
  have hs : multiplicity A (A u).shift + multiplicity A (A v).shift ≤ Fintype.card ι := by
    rw [multiplicity,multiplicity,← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · exact Finset.disjoint_left.mpr fun i hi hi' =>
        h.lt.ne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hi').2)
  have h₁ := Nat.mul_le_mul_right (multiplicity A (A u).shift) ha
  have h₂ := Nat.mul_le_mul_right (multiplicity A (A v).shift) hb
  omega

end Poly.Lift
