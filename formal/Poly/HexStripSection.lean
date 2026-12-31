module

public import Poly.HexStripLinear

@[expose] public section

/-! The two conserved lattice coordinates of octagon-grid, §1.
Coordinates are normalized to outer side length one. The subgroup
formulation also applies to even lattice spacing. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta HexArrows

variable {k m : ℕ} (R : Rows 4 k m)
abbrev Dir := Fin 4

def X (z : ℂ) (j : Dir) : ℝ := R.T.lift R.hn z j

def signedSum (z : ℂ) (i : Dir) : ℝ :=
  σ i (i+1) * R.X z (i+1) + σ i (i-1) * R.X z (i-1)

theorem sign_mem (G : AddSubgroup ℝ) (i j : Dir) (x : ℝ) :
    σ i j * x ∈ G ↔ x ∈ G := by
  unfold σ polarity
  split <;> simp [G.neg_mem_iff]

theorem perp_amount (s : Fin k) : R.amount s (R.axis s + 2) = R.span 2 := by
  rw [amount_eq,add_sub_cancel_left,show -(2:Dir) = 2 by decide,ite_self]

theorem adj_amount (s : Fin k) :
    R.amount s (R.axis s + 1) + R.amount s (R.axis s - 1) = 2 * R.span 2 := by
  have e := R.span_total (r := 1) (t := 2) (by decide) (by decide) (by decide)
  rw [amount_eq,amount_eq,add_sub_cancel_left,
    show R.axis s - 1 - R.axis s = -1 by abel,neg_neg]
  split
  · exact (add_comm ..).trans e
  · exact e

theorem perp_section (G : AddSubgroup ℝ) (h1 : 1 ∈ G) (hw : R.w ∈ G) (hL : R.span 2 ∈ G)
    (i : Dir) : R.Section i (fun z => R.X z (i+2) ∈ G) := by
  let c (j : Dir) : ℝ := if j = i+2 then 1 else 0
  have e (z : ℂ) : R.score c z = R.X z (i+2) := by simp [score,c,X]
  simp_rw [← e]
  apply R.linear_section
  · simp [c,show (2:Dir) ≠ 0 by decide]
  · intro j; unfold c; split; exact h1; exact G.zero_mem
  · intro j; unfold c; split <;> simp [hw,G.zero_mem]
  · intro s hs
    simp only [c,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte,hs]
    have he := R.run_abs s (R.axis s + 2)
    rw [R.perp_amount] at he
    rcases le_total 0 (R.run s (R.axis s + 2)) with hh|hh
    · rw [abs_of_nonneg hh] at he; rwa [he]
    · rw [abs_of_nonpos hh] at he
      exact G.neg_mem_iff.mp (he ▸ hL)

theorem adj_section (G : AddSubgroup ℝ) (h1 : 1 ∈ G) (hw : R.w ∈ G)
    (hL : 2 * R.span 2 ∈ G) (i : Dir) :
    R.Section i (fun z => R.signedSum z i ∈ G) := by
  let c (j : Dir) : ℝ := (if j = i+1 then σ i (i+1) else 0) +
    (if j = i-1 then σ i (i-1) else 0)
  have e (f : Dir → ℝ) : ∑ j, c j * f j =
      σ i (i+1) * f (i+1) + σ i (i-1) * f (i-1) := by
    simp [c,add_mul,Finset.sum_add_distrib,ite_mul]
  have eq (z) : R.score c z = R.signedSum z i := e (R.X z)
  simp_rw [← eq]
  apply R.linear_section
  · simp [c,show (1:Dir) ≠ 0 by decide,(show ∀ i : Dir, i ≠ i-1 by decide) i]
  · intro j
    have hs (a b : Dir) : σ a b ∈ G := by simpa using (sign_mem G a b 1).mpr h1
    unfold c
    exact G.add_mem (by split; exact hs ..; exact G.zero_mem) (by split; exact hs ..; exact G.zero_mem)
  · intro j
    unfold c
    rw [add_mul,ite_mul,ite_mul,zero_mul]
    apply G.add_mem <;> split <;> first | exact (sign_mem ..).mpr hw | exact G.zero_mem
  · intro s hs
    obtain ⟨a,ha,he⟩ := R.signed_run s
    rw [e,hs,he,he,← mul_add,R.adj_amount]
    rcases ha with rfl|rfl <;> simp [hL,G.neg_mem_iff]

def grid (M : ℕ) : AddSubgroup ℝ where
  carrier := {x | OnGrid M x}
  zero_mem' := OnGrid.zero M
  add_mem' := OnGrid.add
  neg_mem' := OnGrid.neg

theorem grid_unit {M p : ℕ} (hp : 0 < p) (h : p ∣ M) : 1/(p:ℝ) ∈ grid M := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨t,?_⟩
  push_cast
  field_simp

namespace PerpData
variable {R} (D : R.PerpData)

def M := Nat.lcm D.p D.q
def H := D.q / D.g
def L := D.p / D.g

theorem r_eq : D.r = 2 :=
  (show ∀ r : Dir, r ≠ 0 → -r = r → r = 2 by decide) D.r D.hr D.hs

theorem Mpos : 0 < D.M := Nat.lcm_pos D.hp D.hq

theorem width_grid : R.w ∈ grid D.M := by
  rw [D.width]; exact grid_unit D.hp (Nat.dvd_lcm_left ..)

theorem trace_grid : R.span 2 ∈ grid D.M := by
  rw [← D.r_eq,D.trace]; exact grid_unit D.hq (Nat.dvd_lcm_right ..)

theorem sections (i : Dir) :
    R.Section i (fun z => R.X z (i+2) ∈ grid D.M) ∧
    R.Section i (fun z => R.signedSum z i ∈ grid D.M) := by
  have ht : 2 * R.span 2 ∈ grid D.M := by
    rw [two_mul]; exact (grid _).add_mem D.trace_grid D.trace_grid
  exact ⟨R.perp_section _ (OnGrid.one _) D.width_grid D.trace_grid i,
    R.adj_section _ (OnGrid.one _) D.width_grid ht i⟩

end PerpData
end Poly.HexStrip.Rows
