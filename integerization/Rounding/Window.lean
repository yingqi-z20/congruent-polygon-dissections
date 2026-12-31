module

public import Rounding.Atlas
public import Rounding.AverageShift
public import Rounding.CutChain
public import Rounding.Walk

/-! Quantitative geometry of coordinate windows. The statements use only
the atlas bounds, uniformly in the center, chart and finite test graph. -/

@[expose] public section
noncomputable section
namespace Rounding

/-- Bound the size of a rectangular boundary layer by a first difference.
The radius factor in `pow_gap_mul` cancels when the outer side is positive. -/
theorem pow_gap_le {a b : ℕ} (hab : b ≤ a) (d : ℕ) :
    a^d - b^d ≤ d * (a-b) * a^(d-1) := by
  by_cases ha : a = 0
  · have hb : b = 0 := by omega
    simp [ha,hb]
  cases d with
  | zero => simp
  | succ d =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero ha)
    rw [Nat.succ_sub_one, mul_assoc _ (a^d), ← pow_succ]
    exact pow_gap_mul hab (d+1)

namespace Atlas
open scoped Classical
variable {V E : Type} {G : Graph V E} {B d : ℕ} (A : Atlas G d B)

theorem src_card (c : V) (s : Finset E) (z : Grid d) :
    (s.filter fun e => A.π c (G.src e) = z).card ≤ B^2 := by
  have h : (s.filter fun e => A.π c (G.src e) = z) ⊆ (A.fiber c z).biUnion A.star := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨G.src e, (A.mem_fiber ..).mpr (Finset.mem_filter.mp he).2,
      (A.mem_star ..).mpr (.inl rfl)⟩
  calc
    _ ≤ ((A.fiber c z).biUnion A.star).card := Finset.card_le_card h
    _ ≤ ∑ x ∈ A.fiber c z, (A.star x).card := Finset.card_biUnion_le
    _ ≤ (A.fiber c z).card * B := by
      simpa only [smul_eq_mul] using (A.fiber c z).sum_le_card_nsmul
        (fun x => (A.star x).card) B (fun x _ => A.degree x)
    _ ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (A.fiber_card c z)

include A in
theorem incident_card (s : Finset E) (x : V) :
    (s.filter fun e => G.src e = x ∨ G.dst e = x).card ≤ B := by
  refine le_trans (Finset.card_le_card ?_) (A.degree x)
  intro e he
  exact (A.mem_star ..).mpr (Finset.mem_filter.mp he).2

theorem verts_card (c : V) (m : ℕ) : (A.verts c m).card ≤ vol d m * B := by
  refine Finset.card_biUnion_le.trans ?_
  simpa only [smul_eq_mul, card_box, vol] using
    (box (0 : Grid d) m).sum_le_card_nsmul
      (fun z => (A.fiber c z).card) B (fun z _ => A.fiber_card c z)

theorem edges_card (c : V) (m : ℕ) : (A.edges c m).card ≤ vol d m * B^2 := by
  have h := card_over_sites (p := fun e => A.π c (G.src e))
    (A.src_card c (A.edges c m)) (box (0 : Grid d) m)
  rw [Finset.filter_true_of_mem (fun e he => (A.mem_edges c m e).mp he),card_box] at h
  exact h

private theorem inside {x y z : Grid d} {m n r : ℕ}
    (hy : y ∈ box x m) (hz : z ∈ box y n) (h : m+n ≤ r) : z ∈ box x r := by
  apply mem_box.mpr
  intro i
  have h₁ := mem_box.mp hy i
  have h₂ := mem_box.mp hz i
  have h₃ := abs_sub_le (z i) (y i) (x i)
  omega

/-- If an edge of the outer window has an endpoint off the core, then
its source lies in the annulus of radii l-B and l+w. -/
theorem noninner_card (c : V) (l w : ℕ) (hl : B ≤ l) :
    ((A.edges c (l+w)).filter fun e => ¬ G.inner (A.verts c l) e).card ≤
      B^2*d*(2*(w+B))*(2*(l+w)+1)^(d-1) := by
  let s := A.edges c (l+w)
  let t := box (0 : Grid d) (l+w) \ box 0 (l-B)
  have h : (s.filter fun e => ¬ G.inner (A.verts c l) e) ⊆
      s.filter (fun e => A.π c (G.src e) ∈ t) := by
    intro e he
    obtain ⟨hes,hn⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hes,Finset.mem_sdiff.mpr
      ⟨(A.mem_edges ..).mp hes, fun hi => hn ?_⟩⟩
    exact ⟨(A.mem_verts ..).mpr (mem_box.mpr fun i =>
      (mem_box.mp hi i).trans (by omega)),
      (A.mem_verts ..).mpr (inside hi (A.span c e) (by omega))⟩
  have sub : box (0 : Grid d) (l-B) ⊆ box 0 (l+w) := by
    intro x hx
    exact mem_box.mpr (fun i => (mem_box.mp hx i).trans (by omega))
  have ht : t.card ≤ d*(2*(w+B))*(2*(l+w)+1)^(d-1) := by
    unfold t
    rw [Finset.card_sdiff_of_subset sub,card_box,card_box]
    have hp := pow_gap_le (show 2*(l-B)+1 ≤ 2*(l+w)+1 by omega) d
    rw [show 2*(l+w)+1 - (2*(l-B)+1) = 2*(w+B) by omega] at hp
    exact hp
  refine (Finset.card_le_card h).trans ((card_over_sites
    (p := fun e => A.π c (G.src e)) (A.src_card c s) t).trans ?_)
  exact (Nat.mul_le_mul_right (B^2) ht).trans_eq (by ring)

theorem verts_image (c : V) (l : ℕ) :
    (A.verts c l).image (A.π c) = box 0 l := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (A.mem_verts ..).mp hx
  · intro hz
    obtain ⟨x,rfl⟩ := A.onto c z
    exact Finset.mem_image_of_mem _ ((A.mem_verts ..).mpr hz)

theorem short_chain (c : V) (l : ℕ) (x : V) (hx : A.π c x ∈ box 0 l)
    (y : V) (hxy : A.π c y ∈ box (A.π c x) 1) :
    ∃ w, G.Chain (A.edges c (l+B^2)) w x y ∧
      ∀ a ∈ A.edges c (l+B^2), |w a| ≤ (B : ℝ) ∧
        (w a ≠ 0 → A.π c (G.src a) ∈ box (A.π c x) (B^2)) :=
  (A.short c x y hxy).chain _ (A.π c) (A.span c)
    (fun _ he => (A.mem_edges ..).mpr (inside hx he le_rfl))

theorem expansion (c : V) (l : ℕ) :
    G.Expansion (A.verts c l) (A.edges c (l+B^2))
      ((Graph.cutFactor B d : ℝ) * (2*(l : ℝ)+1)) := by
  refine G.expansion_of_chain (S := A.edges c (l+B^2)) (A.verts_image c l) ?_
    (fun _ he _ => he) ?_
  · intro z
    apply le_trans (Finset.card_le_card ?_) (A.fiber_card c z)
    intro x hx
    exact (A.mem_fiber ..).mpr (Finset.mem_filter.mp hx).2
  · intro x hx y _ hxy
    obtain ⟨w,hw,hn⟩ := A.short_chain c l x ((A.mem_verts ..).mp hx) y hxy
    refine ⟨w,hw,fun e he => ⟨(hn e he).1.trans ?_,(hn e he).2⟩⟩
    exact Nat.cast_le.mpr (Nat.le_self_pow (by decide) B)

end Atlas
end Rounding
