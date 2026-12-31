module

public import Poly.OctBoundarySeam

@[expose] public section

/-! Classification of common segments. Distinct cells are either successive
members of a strip or meet only along exposed sides. The argument applies
to all points of contact, including endpoints strictly inside a longer side. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Hepta Set

variable {k m : ℕ} {R : Rows 4 k m}
abbrev Index (k m : ℕ) := Fin k × Fin m

def Next (i j : Index k m) : Prop := i.1 = j.1 ∧ i.2.val+1 = j.2.val

theorem Next.join {i j : Index k m} (h : Next i j) (R : Rows 4 k m) :
    R.T.p j = R.T.p i + R.T.v i ∧ R.T.u j = R.T.u i ∧
    polarity (height (R.T.u i) (R.T.v i)) = polarity (height (R.T.u j) (R.T.v j)) := by
  rcases i with ⟨s,l⟩
  rcases j with ⟨r,q⟩
  change s = r ∧ l.val+1 = q.val at h
  obtain ⟨rfl,hq⟩ := h
  have ht : l.val+1 < m := by omega
  refine ⟨?_,R.same s q l,(R.same_polarity s l).trans (R.same_polarity s q).symm⟩
  have e : (⟨l.val+1,ht⟩ : Fin m) = q := Fin.ext hq
  simpa only [e] using R.link s l.val ht

theorem Next.shared {i j : Index k m} (h : Next i j) {z : ℂ}
    (hi : z ∈ R.T.tile i) (hj : z ∈ R.T.tile j) :
    ∃ a ∈ Icc (0:ℝ) 1, z = R.T.p j + a • R.T.u j := by
  obtain ⟨he,hu,hv⟩ := h.join R
  have hw := R.T.hv j
  rw [hu] at hv hw
  rw [Paving.tile,he,hu] at hj
  rw [he,hu]
  exact Seam.shared (R.T.hv i) hw hv hi hj

theorem Next.inside {i j : Index k m} (h : Next i j) (R : Rows 4 k m)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    R.T.p j + a • R.T.u j ∈ interior (R.T.tile i ∪ R.T.tile j) := by
  obtain ⟨he,hu,hv⟩ := h.join R
  have hw := R.T.hv j
  rw [hu] at hv hw
  rw [Paving.tile,Paving.tile,he,hu]
  exact Seam.interior_joint _ (R.T.hu i) (R.T.hv i) hw hv ha

/-- Points away from the interior of the cell and both possible joints. -/
structure Exposed (R : Rows 4 k m) (i : Index k m) (z : ℂ) : Prop where
  tile : z ∉ interior (R.T.tile i)
  joint : ∀ j, Next i j ∨ Next j i → z ∉ interior (R.T.tile i ∪ R.T.tile j)

variable {i j : Index k m} {x y z : ℂ}

theorem exposed_outer (i : Index k m) (hz : z ∉ interior (frame 8 1)) :
    Exposed R i z :=
  ⟨fun h => hz (interior_mono (R.T.sub i) h), fun j _ h =>
    hz (interior_mono (union_subset (R.T.sub i) (R.T.sub j)) h)⟩

private theorem regular (R : Rows 4 k m) (i : Index k m) :
    closure (interior (R.T.tile i)) = R.T.tile i :=
  ((R.T.cell i).body.convex.closure_interior_eq_closure_of_nonempty_interior
    (R.T.cell i).thick).trans (R.T.cell i).body.closed.closure_eq

theorem exposed_other (hne : i ≠ j) (h : ¬ Next i j) (h' : ¬ Next j i)
    (hz : z ∈ R.T.tile j) : Exposed R i z := by
  have hd (r : Index k m) (hr : r ≠ j) : Disjoint (R.T.tile r) (interior (R.T.tile j)) := by
    rw [← regular R r]
    exact (R.T.tiling.apart hr).closure_left isOpen_interior
  constructor
  · rw [← regular R j] at hz
    exact disjoint_right.mp ((R.T.tiling.apart hne).closure_right isOpen_interior) hz
  intro r hr
  have hne' : r ≠ j := by
    rintro rfl
    exact hr.elim h h'
  have hd' : Disjoint (interior (R.T.tile i ∪ R.T.tile r)) (interior (R.T.tile j)) :=
    (disjoint_union_left.mpr ⟨hd _ hne,hd _ hne'⟩).mono_left interior_subset
  rw [← regular R j] at hz
  exact disjoint_right.mp (hd'.closure_right isOpen_interior) hz

theorem mid_mem (hx : x ∈ R.T.tile i) (hy : y ∈ R.T.tile i) :
    (1/2:ℝ) • (x+y) ∈ R.T.tile i := by
  rw [smul_add]
  exact (R.T.cell i).body.convex hx hy (by norm_num) (by norm_num) (by norm_num)

theorem Exposed.start (hz : Exposed R i z) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (he : z = R.T.p i + a • R.T.u i) : i.2 = R.first := by
  by_contra h
  have hl : i.2.val ≠ 0 := fun h' => h (Fin.ext h')
  let r : Index k m := (i.1,⟨i.2.val-1,by omega⟩)
  have hr : Next r i := ⟨rfl,Nat.sub_add_cancel (by omega)⟩
  apply hz.joint r (Or.inr hr)
  rw [union_comm,he]
  exact hr.inside R ha

theorem Exposed.finish (hz : Exposed R i z) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (he : z = R.T.p i + R.T.v i + a • R.T.u i) : i.2 = R.last := by
  by_contra h
  have hl : i.2.val + 1 < m := by
    unfold last at h
    exact lt_of_not_ge fun h' => h (Fin.ext (by change i.2.val = m-1; omega))
  let r : Index k m := (i.1,⟨i.2.val+1,hl⟩)
  have hr : Next i r := ⟨rfl,rfl⟩
  have hi := hr.inside R ha
  rw [(hr.join R).1,(hr.join R).2.1,← he] at hi
  exact hz.joint r (Or.inl hr) hi

private theorem strict_avg {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (h : a ≠ b) : (a+b)/2 ∈ Ioo (0:ℝ) 1 := by
  rcases lt_or_gt_of_ne h with h|h <;> constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

/-- It suffices to check increments on traces and the two extreme sweeps.
An internal sweep cannot pass through an exposed midpoint. -/
theorem on_side (hx : x ∈ R.T.tile i) (hy : y ∈ R.T.tile i)
    (hne : x ≠ y) (hm : Exposed R i ((1/2:ℝ) • (x+y))) (P : ℂ → ℂ → Prop)
    (hL : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      P (R.T.p i + a • R.T.v i) (R.T.p i + b • R.T.v i))
    (hR : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      P (R.T.p i + R.T.u i + a • R.T.v i) (R.T.p i + R.T.u i + b • R.T.v i))
    (hA : i.2 = R.first → ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      P (R.T.p i + a • R.T.u i) (R.T.p i + b • R.T.u i))
    (hB : i.2 = R.last → ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      P (R.T.p i + R.T.v i + a • R.T.u i) (R.T.p i + R.T.v i + b • R.T.u i)) :
    P x y := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨c,hc,d,hd,rfl⟩ := hy
  have he : (1/2:ℝ) • ((R.T.p i + a • R.T.u i + b • R.T.v i) +
      (R.T.p i + c • R.T.u i + d • R.T.v i)) =
      R.T.p i + ((a+c)/2) • R.T.u i + ((b+d)/2) • R.T.v i := by
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_ofNat,Complex.ofReal_one]
    ring
  rw [he] at hm
  have hnot (hu : (a+c)/2 ∈ Ioo (0:ℝ) 1) (hv : (b+d)/2 ∈ Ioo (0:ℝ) 1) : False := by
    apply hm.tile
    rw [Paving.tile,para_interior _ (R.T.hu i) (R.T.hv i)]
    exact ⟨((a+c)/2,(b+d)/2),⟨hu,hv⟩,paraMap_apply ..⟩
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := by rintro rfl; exact hne rfl
    rcases ha.1.eq_or_lt with h|h
    · subst a
      simp only [zero_smul,add_zero]
      exact hL _ hb _ hd
    rcases ha.2.eq_or_lt with h'|h'
    · subst a
      simp only [one_smul]
      exact hR _ hb _ hd
    exact (hnot ⟨by linarith,by linarith⟩ (strict_avg hb hd hbd)).elim
  have hu := strict_avg ha hc hac
  have hbd : b = d := by
    by_contra h
    exact hnot hu (strict_avg hb hd h)
  subst d
  rcases hb.1.eq_or_lt with h|h
  · subst b
    simp only [zero_smul,zero_div,add_zero] at hm ⊢
    exact hA (hm.start hu rfl) _ ha _ hc
  rcases hb.2.eq_or_lt with h'|h'
  · subst b
    have h : ((1:ℝ)+1)/2 = 1 := by norm_num
    simp only [h,one_smul] at hm
    rw [one_smul,add_right_comm,add_right_comm (R.T.p i) (c • R.T.u i)]
    exact hB (hm.finish hu (add_right_comm ..)) _ ha _ hc
  exact (hnot hu ⟨by linarith,by linarith⟩).elim

end Poly.HexStrip.Rows.Oct
