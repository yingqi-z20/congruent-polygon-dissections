module

public import Poly.Spread

@[expose] public section

/-! Regroup the 2n images by rotation blocks. For a doubled number of
blocks, reflect the second copy and reverse its local order. -/
noncomputable section
namespace Poly
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n k : ℕ}

/-- A single witness for the centred and maximum-diameter constructions. -/
def FullCorners (n k : ℕ) : Prop :=
  ∃ D : Dissection n k, (∀ i, D.f i 0 = 0) ∧ ∀ i, crown n 1 ⊆ D.part i

namespace Fundamental

theorem assemble {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]
    (hn : 3 ≤ n) (a : ι → Bool × Fin n) (b : κ → Bool × Fin n)
    (hk : Fintype.card ι = k) (hc : 2*n = Fintype.card ι * Fintype.card κ)
    (hp : ∀ t, ∃ i j, (sym n (b j)).trans (sym n (a i)) = sym n t) :
    FullCorners n k := by
  have hn' : 0 < n := by omega
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  let A := fun j => sym n (b j) '' spread hn
  have hr (j) : Region (A j) := (spread_region hn).image _
  have ht (t) : (interior (sym n t '' spread hn)).Nonempty := by
    rw [← iso_int]
    exact (spread_thick hn).image _
  have hi : (interior (⋃ j, A j)).Nonempty :=
    (ht (b j₀)).mono (interior_mono (subset_iUnion A j₀))
  let f := fun i => sym n (a i)
  have h : Tiling (frame n 1) (fun p : ι × κ => f p.1 '' A p.2) := by
    apply (spread_tiling hn).relabel ht _ (by simpa using hc)
    intro t
    obtain ⟨i,j,he⟩ := hp t
    refine ⟨(i,j),?_⟩
    change sym n (a i) '' (sym n (b j) '' spread hn) = _
    rw [← he, image_image]
    rfl
  have h' : Tiling (frame n 1) (fun i => f i '' (⋃ j, A j)) := by
    simp_rw [image_iUnion]
    exact Tiling.group (B := fun i j => f i '' A j) h
      (fun i j => ((hr j).image _).closed)
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨⟨_, fun i => f (e i), region_iUnion hr, hi,
    (h'.reindex e).cover, (h'.reindex e).apart⟩,fun i => sym_zero _,?_⟩
  intro i
  have lift (s : Bool × Fin n) {Q : Set ℂ} (hQ : crown n 1 ⊆ Q) :
      crown n 1 ⊆ sym n s '' Q :=
    (sym_crown hn' s).symm.subset.trans (image_mono hQ)
  exact lift (a (e i)) ((lift (b j₀) (spread_contains hn)).trans (subset_iUnion A j₀))

variable {d : ℕ}

theorem row (he : n = k*d) (hd : 0 < d) (l : Fin n) :
    ∃ (i : Fin k) (j : Fin d), i.val * d + j.val = l.val := by
  have h : l.val / d < k := (Nat.div_lt_iff_lt_mul hd).mpr (he ▸ l.isLt)
  exact ⟨⟨_,h⟩,⟨_,Nat.mod_lt l.val hd⟩, (add_comm _ _).trans (Nat.mod_add_div' l.val d)⟩

theorem blocks (hn : 3 ≤ n) (he : n = k*d) : FullCorners n k ∧ FullCorners n (2*k) := by
  have hn' : 0 < n := by omega
  have hd := Nat.pos_of_mul_pos_left (show 0 < k*d from he ▸ hn')
  let : NeZero d := ⟨hd.ne'⟩
  constructor
  · let a := fun i : Fin k => (false, idx hn' (i.val*d))
    let b := fun j : Bool × Fin d => (j.1, idx hn' j.2.val)
    apply assemble hn a b (Fintype.card_fin k) (by simp [he]; ring)
    rintro ⟨ε,l⟩
    obtain ⟨i,j,hj⟩ := row he hd l
    refine ⟨i,(ε,j),IsometryEquiv.ext fun z => ?_⟩
    simp only [IsometryEquiv.trans_apply, sym_apply, a,b, pow_idx, Bool.false_eq_true,
      ite_false, ← mul_assoc, ← pow_add,hj]
  · let a := fun i : Bool × Fin k =>
      (i.1, idx hn' (i.2.val*d + if i.1 then d-1 else 0))
    let b := fun j : Fin d => (false, idx hn' j.val)
    apply assemble hn a b (by simp) (by simp [he,mul_assoc])
    rintro ⟨ε,l⟩
    obtain ⟨i,j,hj⟩ := row he hd l
    cases ε
    · refine ⟨(false,i),j,IsometryEquiv.ext fun z => ?_⟩
      simp only [IsometryEquiv.trans_apply, sym_apply, a,b, pow_idx, Bool.false_eq_true,
        ite_false, add_zero, ← mul_assoc, ← pow_add,hj]
    · let j' : Fin d := ⟨d-1-j.val,by omega⟩
      have hr : i.val*d + (d-1) = l.val + j'.val := by dsimp [j']; omega
      refine ⟨(true,i),j',IsometryEquiv.ext fun z => ?_⟩
      simp only [IsometryEquiv.trans_apply,sym_apply,a,b,pow_idx,Bool.false_eq_true,
        ite_false,ite_true,map_mul,hr,pow_add]
      rw [mul_assoc, ← mul_assoc (root n ^ j'.val), root_mul_conj, one_mul]

end Fundamental

/-- All pieces may be required to contain every vertex simultaneously. -/
theorem full_corners_of_dvd (hn : 3 ≤ n) (hk : k ∣ 2*n) : FullCorners n k := by
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨m,rfl⟩ := he
    rw [← two_mul] at hk ⊢
    obtain ⟨d,hd⟩ := Nat.dvd_of_mul_dvd_mul_left zero_lt_two hk
    exact (Fundamental.blocks hn hd).2
  · obtain ⟨d,hd⟩ := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hk
    exact (Fundamental.blocks hn hd).1

theorem splits_of_dvd (hn : 3 ≤ n) (hk : k ∣ 2*n) : Splits n k :=
  ⟨(full_corners_of_dvd hn hk).choose⟩

theorem centered_iff (hn : 3 ≤ n) :
    (∃ (D : Dissection n k) (x : ℂ), ∀ i, D.f i x = 0) ↔ k ∣ 2*n := by
  constructor
  · rintro ⟨D,x,h⟩
    exact D.center_dvd (by omega) h
  · intro hk
    obtain ⟨D,h,_⟩ := full_corners_of_dvd hn hk
    exact ⟨D,0,h⟩

theorem full_corners_iff (hn : 3 ≤ n) : FullCorners n k ↔ k ∣ 2*n := by
  refine ⟨?_,full_corners_of_dvd hn⟩
  rintro ⟨D,h,_⟩
  exact D.center_dvd (by omega) h

theorem diameter_of_dvd (hn : 3 ≤ n) (hk : k ∣ 2*n) :
    ∃ D : Dissection n k, Metric.diam D.P = Metric.diam (frame n 1) := by
  obtain ⟨D,_,hc⟩ := full_corners_of_dvd hn hk
  obtain ⟨i,_⟩ := D.covered (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  refine ⟨D,?_⟩
  rw [← D.diam_part i]
  exact diam_of_corners (by omega) (D.sub i) (hc i rfl)
    (hc i (root_pow_crown (by omega) _))

end Poly
