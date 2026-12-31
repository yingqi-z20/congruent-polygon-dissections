module

public import Poly.HexStripEven

@[expose] public section

/-! Conservation along sections of a prescribed direction.

A section crosses a whole row swept in that direction, or just one
face swept in another direction. A condition on endpoints which is
preserved by both types of move and holds at the outside must hold
everywhere. The proof weights the edge flux only at bad endpoints.
Each bad move has strictly negative flux, even when edges meet at T-joints. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta

variable {n k m : ℕ} [NeZero n] (R : Rows n k m)

def base (s : Fin k) := R.T.p (s,R.first)
def tipEnd (s : Fin k) := R.T.p (s,R.last) + R.T.v (s,R.last)
def sweep (s : Fin k) := R.T.u (s,R.first)

theorem along_row (s : Fin k) (F : ℂ → ℝ) :
    ∑ l, (F (R.T.p (s,l) + R.T.v (s,l)) - F (R.T.p (s,l))) =
      F (R.tipEnd s) - F (R.base s) := by
  let g (l : ℕ) := if hl : l < m then F (R.T.p (s,⟨l,hl⟩)) else F (R.tipEnd s)
  have hg : g 0 = F (R.base s) := by simp only [g,dite_eq_left R.hm]; rfl
  have hg' : g m = F (R.tipEnd s) := by simp [g]
  rw [← hg,← hg',← Finset.sum_range_sub,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  simp only [g,dite_eq_left l.isLt]
  by_cases hl : l.val+1 < m
  · rw [dite_eq_left hl,R.link s l.val hl]
  · have h : l = R.last := Fin.ext (by simp only [last]; omega)
    rw [dite_eq_right hl,h,tipEnd]

def sectionFlux (i : Fin n) (W : ℂ → ℝ) (s : Fin k) : ℝ :=
  ∑ l, flux (R.T.tile (s,l)) (edge i) W

theorem sectionFlux_eq (i : Fin n) (W : ℂ → ℝ) {s : Fin k} (hs : i = R.axis s) :
    R.sectionFlux i W s =
      polarity (height (R.sweep s) (R.T.v (s,R.first))) *
      (W (R.tipEnd s) - W (R.tipEnd s + R.sweep s) -
        (W (R.base s) - W (R.base s + R.sweep s))) := by
  let F (z : ℂ) := W z - W (z + R.sweep s)
  have he := R.along_row s F
  rw [sectionFlux,← show F (R.tipEnd s) - F (R.base s) = _ from rfl,← he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have e : height (edge i) (R.T.u (s,l)) = 0 := by
    rw [R.A.height_u R.hn,R.hu]; exact hs
  rw [Paving.tile,flux_para (R.T.hu _) (R.T.hv _) (edge_ne R.hn i),
    ite_eq_left (Or.inl e),ite_eq_left e,mul_one]
  have hp := R.same_polarity s l
  unfold polarity at hp
  rw [hp,show R.T.u (s,l) = R.sweep s from R.same s l _]
  simp only [F,sweep,polarity,show R.T.p (s,l) + R.T.v (s,l) + R.T.u (s,R.first) =
      R.T.p (s,l) + R.T.u (s,R.first) + R.T.v (s,l) by abel]
  congr 1
  abel

/-- Four corners of a complete crossing have the same status. -/
def Stable (P : ℂ → Prop) (x y u : ℂ) : Prop :=
  (P (x+u) ↔ P x) ∧ (P y ↔ P x) ∧ (P (y+u) ↔ P x)

structure Section (i : Fin n) (P : ℂ → Prop) : Prop where
  outer : ∀ l : ℕ, l ≤ n → P (root (2*n)^l) ∧ P (-(root (2*n)^l))
  along : ∀ s, i = R.axis s → Stable P (R.base s) (R.tipEnd s) (R.sweep s)
  across : ∀ s l, i = R.A.V (s,l) → Stable P (R.T.p (s,l))
    (R.T.p (s,l) + R.T.u (s,l)) (R.T.v (s,l))

namespace Section
variable {R} {i : Fin n} {P : ℂ → Prop} (H : R.Section i P)
open Classical

private def mask (i : Fin n) (P : ℂ → Prop) (z : ℂ) : ℝ :=
  if P z then 0 else weight (edge i) z

include H

private theorem whole {s : Fin k} (hs : i = R.axis s) :
    R.sectionFlux i (mask i P) s =
      if P (R.base s) then 0 else R.sectionFlux i (weight (edge i)) s := by
  obtain ⟨ha,hb,hc⟩ := H.along s hs
  rw [R.sectionFlux_eq i _ hs,R.sectionFlux_eq i _ hs]
  by_cases h : P (R.base s) <;> simp [mask,ha,hb,hc,h]

private theorem leg {s : Fin k} (hs : i ≠ R.axis s) (l : Fin m) :
    flux (R.T.tile (s,l)) (edge i) (mask i P) =
      if i = R.A.V (s,l) ∧ ¬P (R.T.p (s,l)) then
        flux (R.T.tile (s,l)) (edge i) (weight (edge i)) else 0 := by
  simp only [Paving.tile,flux_para (R.T.hu _) (R.T.hv _) (edge_ne R.hn i),
    R.A.height_u R.hn,R.A.height_v R.hn,R.hu,hs,false_or,↓reduceIte]
  by_cases h : i = R.A.V (s,l)
  · obtain ⟨ha,hb,hc⟩ := H.across s l h
    by_cases e : P (R.T.p (s,l)) <;> simp [h,mask,ha,hb,hc,e]
  · simp [h]

private theorem leg_nonpos {s : Fin k} (hs : i ≠ R.axis s) (l : Fin m) :
    flux (R.T.tile (s,l)) (edge i) (mask i P) ≤ 0 := by
  rw [H.leg hs]
  split
  · rename_i h
    exact (flux_weight_parallel _ (R.T.hu _) (R.T.hv _) (edge_ne R.hn i)
      (Or.inr ((R.A.height_v R.hn i _).mpr h.1))).le
  · exact le_rfl

omit H in
private theorem whole_neg {s : Fin k} (hs : i = R.axis s) :
    R.sectionFlux i (weight (edge i)) s < 0 := by
  apply Finset.sum_neg _ ⟨R.first,Finset.mem_univ _⟩
  intro l _
  exact flux_weight_parallel _ (R.T.hu _) (R.T.hv _) (edge_ne R.hn i)
    (Or.inl ((R.A.height_u R.hn i _).mpr (hs.trans (R.hu s l).symm)))

private theorem nonpos (s : Fin k) : R.sectionFlux i (mask i P) s ≤ 0 := by
  by_cases hs : i = R.axis s
  · rw [H.whole hs]
    split
    · exact le_rfl
    · exact (whole_neg hs).le
  · exact Finset.sum_nonpos (fun l _ => H.leg_nonpos hs l)

private theorem vanish (s : Fin k) : R.sectionFlux i (mask i P) s = 0 := by
  have h := R.T.sum_flux (edge_ne R.hn i) (mask i P)
  have he := H.outer i.val i.isLt.le
  have he' := H.outer (i.val+1) i.isLt
  rw [R.T.flux_sides R.hn,Fintype.sum_prod_type] at h
  change ∑ s, R.sectionFlux i (mask i P) s = _ at h
  have hz : ∑ s, R.sectionFlux i (mask i P) s = 0 :=
    h.trans (by simp only [mask,he.1,he.2,he'.1,he'.2,↓reduceIte,sub_zero,add_zero])
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun s _ => H.nonpos s)).mp hz s (Finset.mem_univ _)

theorem base {s : Fin k} (hs : i = R.axis s) : P (R.base s) := by
  by_contra h
  have hz := H.vanish s
  rw [H.whole hs,ite_eq_right h] at hz
  exact (whole_neg hs).ne hz

theorem leg_start {s : Fin k} {l : Fin m} (hl : i = R.A.V (s,l)) :
    P (R.T.p (s,l)) := by
  by_contra h
  have hs : i ≠ R.axis s := by rw [hl,← R.hu s l]; exact (R.A.distinct _).symm
  have hz := (Finset.sum_eq_zero_iff_of_nonpos
    (fun l _ => H.leg_nonpos hs l)).mp (H.vanish s) l (Finset.mem_univ _)
  rw [H.leg hs,ite_eq_left ⟨hl,h⟩] at hz
  exact (flux_weight_parallel _ (R.T.hu _) (R.T.hv _) (edge_ne R.hn i)
    (Or.inr ((R.A.height_v R.hn i _).mpr hl))).ne hz

end Section
end Poly.HexStrip.Rows
