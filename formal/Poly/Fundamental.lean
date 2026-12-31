module

public import Poly.Fan
public import Poly.CommonCenter

@[expose] public section

/-! A fundamental triangle for the actual dihedral isometries. -/
noncomputable section
namespace Poly.Fundamental
open Set Hepta Complex Common
open scoped ComplexConjugate

variable {n : ℕ}

def base (hn : 3 ≤ n) := secEquiv hn ⟨0,by omega⟩
def triangle (hn : 3 ≤ n) := base hn '' Fan.half

theorem triangle_cell (hn : 3 ≤ n) : Cell (triangle hn) := by
  rw [triangle,Fan.half_slice]
  exact Fan.slice_cell _ (by norm_num)

theorem base_apply (hn : 3 ≤ n) (p : ℝ × ℝ) :
    base hn p = (p.1:ℂ) + p.2 * root n := by simp [base]

theorem root_mul_conj (n j : ℕ) : root n ^ j * conj (root n ^ j) = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm]
  simp [root]

def idx (hn : 0 < n) (j : ℕ) : Fin n := ⟨j % n, Nat.mod_lt _ hn⟩

theorem pow_idx (hn : 0 < n) (j : ℕ) :
    root n ^ (idx hn j).val = root n ^ j := by
  change root n ^ (j % n) = _
  have h := pow_mod_orderOf (root n) j
  rw [← (root_primitive hn).eq_orderOf] at h
  exact h

def face (b : Bool) : Set (ℝ × ℝ) := {p | (if b then p.swap else p) ∈ Fan.half}

theorem face_cover : (⋃ b, face b) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1} := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨b,h⟩
    cases b <;> simp [face,Fan.half] at h <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx,hy,hs⟩
    rcases le_total p.2 p.1 with h|h
    · exact ⟨false,hy,h,hs⟩
    · exact ⟨true,hx,h, (add_comm _ _).trans_le hs⟩

theorem face_apart : Pairwise fun a b => Disjoint (interior (face a)) (interior (face b)) := by
  have hd : Disjoint (interior (face false)) (interior (face true)) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have he : (p.1-ε/2,p.2) ∈ face false := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [max_lt_iff, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have h₁ : p.2 ≤ p.1-ε/2 := he.2.1
    have h₂ : p.1 ≤ p.2 := (interior_subset hq).2.1
    linarith
  intro a b h
  cases a <;> cases b <;> first | exact hd | exact hd.symm | exact (h rfl).elim

def label (i : Fin n) (b : Bool) : Bool × Fin n :=
  (b, if b then idx (Nat.zero_lt_of_lt i.isLt) (i.val+1) else i)

theorem face_map (hn : 3 ≤ n) (i : Fin n) (b : Bool) (p : ℝ × ℝ) :
    sym n (label i b) (base hn p) = secEquiv hn i (if b then p.swap else p) := by
  rw [sym_apply,base_apply,secEquiv_apply]
  cases b
  · rfl
  · have hc : root n * conj (root n) = 1 := by simpa only [pow_one] using root_mul_conj n 1
    simp only [label, ↓reduceIte, pow_idx, pow_succ, map_add, map_mul, conj_ofReal,
      Prod.fst_swap, Prod.snd_swap]
    linear_combination root n ^ i.val * (p.2:ℂ) * hc

theorem face_image (hn : 3 ≤ n) (i : Fin n) (b : Bool) :
    sym n (label i b) '' triangle hn = secEquiv hn i '' face b := by
  rw [triangle, image_image]
  simp_rw [face_map]
  cases b
  · rfl
  · ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.swap,by simpa [face] using hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.swap,hp,by simp⟩

theorem sector_pairs (hn : 3 ≤ n) (i : Fin n) :
    Tiling (sec n i) (fun b => sym n (label i b) '' triangle hn) := by
  simp_rw [face_image]
  constructor
  · rw [← image_iUnion, face_cover, sec_image]
  · intro a b h
    let e := (secEquiv hn i).toHomeomorph
    change Disjoint (interior (e '' face a)) (interior (e '' face b))
    rw [← e.image_interior, ← e.image_interior, disjoint_image_iff e.injective]
    exact face_apart h

theorem full_tiling (hn : 3 ≤ n) :
    Tiling (frame n 1) (fun a : Bool × Fin n => sym n a '' triangle hn) := by
  apply ((sector_tiling hn).bind (sector_pairs hn)).relabel
  · intro ij
    rw [← iso_int]
    exact (triangle_cell hn).thick.image _
  · exact fun ij => ⟨label ij.1 ij.2, rfl⟩
  · simp [Fintype.card_prod, mul_comm]

end Poly.Fundamental
