module

public import Poly.HexStripTurns

@[expose] public section

/-! Suppressing superfluous collinear subdivision points of a strip.
Choose a shortest representation of the same region. Two successive
legs on one axis would necessarily have the same sign, hence could
be joined without changing that region. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta

private theorem join_para (p u v : ℂ) {c : ℝ} (hc : 0 < c) :
    para p u ((1+c) • v) = para p u v ∪ para (p+v) u (c • v) := by
  have h : 0 < 1+c := by positivity
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rw [smul_smul]
    have hlo := mul_nonneg hb.1 h.le
    have hhi : b*(1+c) ≤ 1+c := mul_le_of_le_one_left h.le hb.2
    rcases le_total (b*(1+c)) 1 with he|he
    · exact Or.inl ⟨a,ha,b*(1+c),⟨hlo,he⟩,rfl⟩
    refine Or.inr ⟨a,ha,(b*(1+c)-1)/c,⟨div_nonneg (by linarith) hc.le,
      (div_le_one hc).mpr (by linarith)⟩,?_⟩
    rw [smul_smul,div_mul_cancel₀ _ hc.ne',sub_smul,one_smul]
    abel
  · rintro (⟨a,ha,b,hb,rfl⟩|⟨a,ha,b,hb,rfl⟩)
    · exact ⟨a,ha,b/(1+c),⟨div_nonneg hb.1 h.le,(div_le_one h).mpr (by linarith [hb.2])⟩,
        by rw [smul_smul,div_mul_cancel₀ _ h.ne']⟩
    · refine ⟨a,ha,(1+b*c)/(1+c),⟨div_nonneg (by nlinarith [hb.1]) h.le,
        (div_le_one h).mpr (by nlinarith [hb.2])⟩,?_⟩
      rw [smul_smul,smul_smul,div_mul_cancel₀ _ h.ne',add_smul,one_smul]
      abel

private theorem combine {ι κ : Type*} [Finite ι] {P : Set ℂ} {A : ι → Set ℂ} {B : κ → Set ℂ}
    (h : Tiling P A) (hc : ∀ i, IsClosed (A i)) (f : ι → κ)
    (he : ∀ j x, x ∈ B j ↔ ∃ i, f i = j ∧ x ∈ A i) : Tiling P B := by
  have hb (j : κ) : B j = ⋃ i : {i // f i = j}, A i := by
    ext x
    rw [he,mem_iUnion]
    exact ⟨fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩,fun ⟨i,hx⟩ => ⟨i,i.property,hx⟩⟩
  constructor
  · rw [← h.cover]
    ext x
    simp only [mem_iUnion,he]
    exact ⟨fun ⟨_,i,_,hx⟩ => ⟨i,hx⟩,fun ⟨i,hx⟩ => ⟨_,i,rfl,hx⟩⟩
  · intro i j hij
    rw [hb,hb]
    apply disjoint_interiors_iUnion (fun t => hc _) (fun t => hc _)
    intro t r
    exact h.apart (fun e => hij (t.property.symm.trans ((congrArg f e).trans r.property)))

namespace Strip
variable {P : Set ℂ}

private theorem shorter (S : Strip P) (l : ℕ) (hl : l+1 < S.m) {c : ℝ} (hc : 0 < c)
    (he : S.p (l+1+1) - S.p (l+1) = c • (S.p (l+1) - S.p l)) :
    ∃ Q : Strip P, Q.m < S.m := by
  let p (j : ℕ) := if j ≤ l then S.p j else S.p (j+1)
  let f (a : Fin S.m) : Fin (S.m-1) :=
    ⟨if a.val ≤ l then a.val else a.val-1,by split <;> omega⟩
  let A (j : Fin S.m) := para (S.p j.val) S.w (S.p (j.val+1) - S.p j.val)
  have eq : S.p (l+1+1) - S.p l = (1+c) • (S.p (l+1) - S.p l) := by
    rw [add_smul,one_smul,← he]
    abel
  refine ⟨⟨S.m-1,by omega,p,S.w,S.wn,?_,?_⟩,by dsimp; omega⟩
  · rintro ⟨j,hj⟩
    change height S.w (p (j+1) - p j) ≠ 0
    rcases lt_trichotomy j l with h|rfl|h
    · rw [show p j = S.p j by simp [p,h.le],show p (j+1) = S.p (j+1) by simp [p,h]]
      exact S.nonparallel ⟨j,by omega⟩
    · rw [show p j = S.p j by simp [p],show p (j+1) = S.p (j+1+1) by simp [p],eq,
        map_smul,smul_eq_mul]
      exact mul_ne_zero (by positivity) (S.nonparallel ⟨j,by omega⟩)
    · rw [show p j = S.p (j+1) by simp [p,h.not_ge],
        show p (j+1) = S.p (j+1+1) by simp [p,show ¬j+1 ≤ l by omega]]
      exact S.nonparallel ⟨j+1,by omega⟩
  · apply combine (A := A) S.tiling (fun t => (para_cell _ S.wn (S.nonparallel t)).body.closed) f
    rintro ⟨j,hj⟩ x
    change x ∈ para (p j) S.w (p (j+1) - p j) ↔ _
    rcases lt_trichotomy j l with h|rfl|h
    · rw [show p j = S.p j by simp [p,h.le],show p (j+1) = S.p (j+1) by simp [p,h]]
      let t : Fin S.m := ⟨j,by omega⟩
      refine ⟨fun hx => ⟨t,Fin.ext (by simp [f,t,h.le]),hx⟩,?_⟩
      rintro ⟨a,ha,hx⟩
      have e := congrArg Fin.val ha
      simp only [f] at e
      have : a = t := Fin.ext (by simp only [t]; split at e <;> omega)
      rw [this] at hx; exact hx
    · rw [show p j = S.p j by simp [p],show p (j+1) = S.p (j+1+1) by simp [p],eq,
        join_para _ _ _ hc,add_sub_cancel,← he]
      let t : Fin S.m := ⟨j,by omega⟩
      let r : Fin S.m := ⟨j+1,by omega⟩
      constructor
      · rintro (hx|hx)
        · exact ⟨t,Fin.ext (by simp [f,t]),hx⟩
        · exact ⟨r,Fin.ext (by simp [f,r]),hx⟩
      · rintro ⟨a,ha,hx⟩
        have e := congrArg Fin.val ha
        simp only [f] at e
        by_cases hh : a.val ≤ j
        · have : a = t := Fin.ext (by simp [hh] at e; exact e)
          rw [this] at hx; exact Or.inl hx
        · have : a = r := Fin.ext (by simp [hh] at e; dsimp [r]; omega)
          rw [this] at hx; exact Or.inr hx
    · rw [show p j = S.p (j+1) by simp [p,h.not_ge],
        show p (j+1) = S.p (j+1+1) by simp [p,show ¬j+1 ≤ l by omega]]
      let t : Fin S.m := ⟨j+1,by omega⟩
      refine ⟨fun hx => ⟨t,Fin.ext (by simp [f,t,show ¬ j+1 ≤ l by omega]),hx⟩,?_⟩
      rintro ⟨a,ha,hx⟩
      have e := congrArg Fin.val ha
      simp only [f] at e
      have : a = t := Fin.ext (by simp only [t]; split at e <;> omega)
      rw [this] at hx; exact hx

private theorem same_leg {k m : ℕ} (R : Rows 4 k m) (s : Fin k) (t r : Fin m)
    (e : R.A.V (s,t) = R.A.V (s,r)) :
    ∃ c : ℝ, 0 < c ∧ R.T.v (s,r) = c • R.T.v (s,t) := by
  let c := R.A.b (s,r) / R.A.b (s,t)
  have hc : c ≠ 0 := div_ne_zero (R.A.hb _) (R.A.hb _)
  have he : R.T.v (s,r) = c • R.T.v (s,t) := by
    rw [R.A.v_eq,R.A.v_eq,e,smul_smul,show c * R.A.b (s,t) = _ from
      div_mul_cancel₀ _ (R.A.hb _)]
  have hp := (R.same_polarity s r).trans (R.same_polarity s t).symm
  rw [R.same s r t,he,map_smul,smul_eq_mul,polarity_mul hc (R.T.hv _)] at hp
  have ho := mul_right_cancel₀ (polarity_ne _) (hp.trans (one_mul _).symm)
  refine ⟨c,?_,he⟩
  by_contra h
  rw [polarity,ite_eq_right h] at ho
  norm_num at ho

private theorem reduced {k : ℕ} (D : Dissection (2*4) k) (S : Strip D.P)
    (h : ∀ Q : Strip D.P, S.m ≤ Q.m) : (S.rows D (by decide)).Reduced := by
  intro s l hl e
  let t : Fin S.m := ⟨l,by omega⟩
  let r : Fin S.m := ⟨l+1,hl⟩
  obtain ⟨c,hc,he⟩ := same_leg (S.rows D (by decide)) s t r e
  have hv : S.p (l+1+1) - S.p (l+1) = c • (S.p (l+1) - S.p l) := by
    apply (D.f s).toRealLinearIsometryEquiv.injective
    rw [map_smul,iso_sub,iso_sub]
    exact he
  obtain ⟨Q,hQ⟩ := S.shorter l hl hc hv
  exact (h Q).not_gt hQ

end Strip

theorem StripDissection.reduced {k : ℕ} (h : StripDissection 8 k) :
    ∃ (m : ℕ) (R : Rows 4 k m), R.Reduced := by
  classical
  change StripDissection (2*4) k at h
  obtain ⟨D,⟨S⟩⟩ := h
  have he : ∃ m : ℕ, ∃ Q : Strip D.P, Q.m = m := ⟨_,S,rfl⟩
  obtain ⟨Q,hQ⟩ := Nat.find_spec he
  exact ⟨_,Q.rows D (by decide),Q.reduced D
    (fun W => hQ.trans_le (Nat.find_min' he ⟨W,rfl⟩))⟩

end Poly.HexStrip
