module

public import Poly.Basic

@[expose] public section

/-! The six closed cells in one sector of the construction of
`even6/sector/oddhalf.md`. We work at circumradius one throughout. In
coordinates based on the even and the odd spoke (in that order), the two
outer layers are cut along x = y and the middle layer along x - y = 1/3. -/

noncomputable section
namespace Poly.OddHalf
open Set

abbrev Slot := Fin 3 × Bool

def simplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def offset (k : Fin 3) : ℝ := if k = 1 then 1 else 0

def block (s : Slot) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    (s.1.val : ℝ) ≤ 3 * (p.1 + p.2) ∧ 3 * (p.1 + p.2) ≤ (s.1.val : ℝ) + 1 ∧
    if s.2 then offset s.1 ≤ 3 * (p.1 - p.2) else 3 * (p.1 - p.2) ≤ offset s.1}

theorem block_cover : (⋃ s, block s) = simplex := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨k,b⟩,hx,hy,_,hu,_⟩
    have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast (show k.val ≤ 2 by omega)
    exact ⟨hx,hy,by dsimp only at hu; linarith⟩
  · rintro ⟨hx,hy,hu⟩
    have choose' (k : Fin 3) (hlo : (k.val : ℝ) ≤ 3 * (p.1 + p.2))
        (hhi : 3 * (p.1 + p.2) ≤ (k.val : ℝ) + 1) : ∃ s, p ∈ block s := by
      rcases le_total (offset k) (3 * (p.1 - p.2)) with h|h
      · exact ⟨(k,true),hx,hy,hlo,hhi,h⟩
      · exact ⟨(k,false),hx,hy,hlo,hhi,h⟩
    by_cases h : 3 * (p.1 + p.2) ≤ 1
    · apply choose' 0 <;> norm_num <;> linarith
    by_cases h' : 3 * (p.1 + p.2) ≤ 2
    · apply choose' 1 <;> norm_num <;> linarith
    apply choose' 2 <;> norm_num <;> linarith

/-- Moving just the first coordinate makes both cutting inequalities strict. -/
private theorem block_strict {k : Fin 3} {b : Bool} {p : ℝ × ℝ}
    (h : p ∈ interior (block (k,b))) :
    (k.val : ℝ) < 3 * (p.1 + p.2) ∧ 3 * (p.1 + p.2) < (k.val : ℝ) + 1 ∧
    if b then offset k < 3 * (p.1 - p.2) else 3 * (p.1 - p.2) < offset k := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hl : (p.1 - ε/2,p.2) ∈ block (k,b) := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  have hr : (p.1 + ε/2,p.2) ∈ block (k,b) := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith)
  simp only [block, mem_ofPred_eq] at hl hr
  refine ⟨by linarith, by linarith, ?_⟩
  cases b <;> simp at hl hr ⊢ <;> linarith

theorem block_apart : Pairwise fun i j => Disjoint (interior (block i)) (interior (block j)) := by
  rintro ⟨k,b⟩ ⟨l,c⟩ h
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨hk,hk',hb⟩ := block_strict hp
  obtain ⟨hl,hl',hc⟩ := block_strict hq
  rcases lt_trichotomy k.val l.val with hkl|hkl|hkl
  · have : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hkl
    linarith
  · obtain rfl := Fin.ext hkl
    cases b <;> cases c <;> first | exact h rfl | simp at hb hc; linarith
  · have : (l.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hkl
    linarith

/-- One half of a layer, before the shift used in the middle layer. -/
def halfLayer (t : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ t ≤ 3 * (p.1 + p.2) ∧ 3 * (p.1 + p.2) ≤ t + 1}

private theorem halfLayer_convex (t : ℝ) : Convex ℝ (halfLayer t) := by
  rintro x ⟨hx,hd,hlo,hhi⟩ y ⟨hy,he,hlo',hhi'⟩ a b ha hb hab
  simp only [halfLayer, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy), ?_, ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hd ha) (mul_le_mul_of_nonneg_left he hb)
  · linarith only [mul_le_mul_of_nonneg_left hlo ha, mul_le_mul_of_nonneg_left hlo' hb,
      congrArg (fun z => z*t) hab]
  · linarith only [mul_le_mul_of_nonneg_left hhi ha, mul_le_mul_of_nonneg_left hhi' hb,
      congrArg (fun z => z*(t+1)) hab]

def corners (t : ℝ) : Set (ℝ × ℝ) :=
  {(t/3,0), ((t+1)/3,0), (t/6,t/6), ((t+1)/6,(t+1)/6)}

theorem corners_finite (t : ℝ) : (corners t).Finite := by
  unfold corners
  exact (((finite_singleton _).insert _).insert _).insert _

/-- Interpolate the endpoints of a cross section, then interpolate within
that section. For t = 0 the two inner corners coincide. -/
theorem halfLayer_hull {t : ℝ} (ht : 0 ≤ t) :
    halfLayer t = convexHull ℝ (corners t) := by
  apply Subset.antisymm
  · rintro ⟨x,y⟩ ⟨hy,hd,hlo,hhi⟩
    dsimp only at hy hd hlo hhi
    let w := 3 * (x+y)
    have hc := convex_convexHull ℝ (corners t)
    have hv := subset_convexHull ℝ (corners t)
    have h₁ : 0 ≤ t+1-w := by dsimp [w]; linarith
    have h₂ : 0 ≤ w-t := by dsimp [w]; linarith
    have h₃ : t+1-w+(w-t) = 1 := by ring
    have ha : (w/3,0) ∈ convexHull ℝ (corners t) := by
      have := hc (hv (show (t/3,0) ∈ corners t by simp [corners]))
        (hv (show ((t+1)/3,0) ∈ corners t by simp [corners])) h₁ h₂ h₃
      convert this using 1
      ext <;> simp
      ring
    have hb : (w/6,w/6) ∈ convexHull ℝ (corners t) := by
      have := hc (hv (show (t/6,t/6) ∈ corners t by simp [corners]))
        (hv (show ((t+1)/6,(t+1)/6) ∈ corners t by simp [corners])) h₁ h₂ h₃
      convert this using 1
      ext <;> simp <;> ring
    by_cases hw : w = 0
    · have hp : (x,y) = (w/3,0) := by
        dsimp [w] at hw ⊢
        ext <;> dsimp only <;> linarith
      exact hp.symm ▸ ha
    have hpos : 0 < w := lt_of_le_of_ne (show 0 ≤ w by dsimp [w]; linarith) (Ne.symm hw)
    have h₄ : 0 ≤ 1 - 6*y/w := sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by dsimp [w]; linarith))
    have h₅ : 0 ≤ 6*y/w := div_nonneg (by linarith) hpos.le
    have h₆ := hc ha hb h₄ h₅ (sub_add_cancel _ _)
    convert h₆ using 1
    ext <;> simp <;> field_simp
    dsimp [w]
    ring
  · apply convexHull_min _ (halfLayer_convex _)
    intro p hp
    simp only [corners, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      simp only [halfLayer,mem_ofPred_eq] <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem halfLayer_thick {t : ℝ} (ht : 0 ≤ t) : (interior (halfLayer t)).Nonempty := by
  let U := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧
    t < 3 * (p.1 + p.2) ∧ 3 * (p.1 + p.2) < t + 1}
  have hc : Continuous (fun p : ℝ × ℝ => 3 * (p.1 + p.2)) := by fun_prop
  have hu : IsOpen U :=
    (isOpen_lt (f := fun _ : ℝ × ℝ => (0:ℝ)) continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter
        ((isOpen_lt (f := fun _ => t) continuous_const hc).inter
          (isOpen_lt (g := fun _ => t + 1) hc continuous_const)))
  have hs : U ⊆ halfLayer t := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  refine ⟨(t/3+1/8,1/24), interior_maximal hs hu ?_⟩
  simp only [U,mem_ofPred_eq]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Poly.OddHalf
