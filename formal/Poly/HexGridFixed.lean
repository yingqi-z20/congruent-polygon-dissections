module

public import Poly.HexGrid
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Two exceptional boards for the **fixed** six-cell tile P.
The board of side four has a short linear obstruction: each admissible
placement has nonnegative total weight, but the whole board has weight −6.
It therefore suffices to check individual placements. -/

namespace Poly.HexGrid

/-- The two coordinates and their negative sum are symmetric. The weight
depends only on the least and greatest absolute coordinate. -/
def weight (p : Site) : ℤ :=
  let a := |p.1|
  let b := |p.2|
  let c := |p.1+p.2|
  let l := min a (min b c)
  let h := max a (max b c)
  if h = 2 then -1
  else if h = 11 then (if l = 1 then -4 else -10)
  else if h = 7 then -4
  else if (l = 2 ∧ h = 10) ∨ (l = 4 ∧ h = 8) then 8
  else 2

private instance boardDec (s : ℕ) (p : Site) : Decidable (board s p) := by
  unfold board valid
  infer_instance

def score (m : Pose) : ℤ := ∑ j : Fin 6, weight (act m (prot j))

theorem weight_sum : (∑ c : Chart 4, weight (chart 4 c)) = -6 := by
  decide +kernel

private theorem check_score : ∀ (c : Fin 12) (i j : Fin 9),
    let m : Pose := ⟨c, (i.val:ℤ)-4, (j.val:ℤ)-4⟩
    (∀ t, board 4 (act m (prot t))) → 0 ≤ score m := by
  decide +kernel

/-- The first centroid restricts both integer shifts to the closed interval
from `-s` to `s`. No bound on the placements is assumed. -/
theorem pose_bounds {s : ℕ} {m : Pose} (h : board s (act m (prot 0))) :
    -(s:ℤ) ≤ m.a ∧ m.a ≤ s ∧ -(s:ℤ) ≤ m.b ∧ m.b ≤ s := by
  have small : ∀ c : Fin 12, |(lin c (prot 0)).1| < 3 ∧ |(lin c (prot 0)).2| < 3 := by
    decide +kernel
  have h0 := small m.code
  simp only [board, act, abs_lt] at h h0
  omega

private theorem pose_finite {s : ℕ} {m : Pose} (h : board s (act m (prot 0))) :
    ∃ i j : Fin (2*s+1), m = ⟨m.code, (i.val:ℤ)-s, (j.val:ℤ)-s⟩ := by
  obtain ⟨a,b,c,d⟩ := pose_bounds h
  refine ⟨⟨(m.a+s).toNat, by omega⟩, ⟨(m.b+s).toNat, by omega⟩, ?_⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ m.a+(s:ℤ) by omega),
    Int.toNat_of_nonneg (show 0 ≤ m.b+(s:ℤ) by omega), add_sub_cancel_right]

theorem score_nonneg (m : Pose) (h : ∀ t, board 4 (act m (prot t))) : 0 ≤ score m := by
  obtain ⟨i,j,hm⟩ := pose_finite (h 0)
  have := check_score m.code i j
  rw [hm] at h ⊢
  exact this h

theorem no_one (m : Pose) : ¬ ∀ t, board 1 (act m (prot t)) := by
  have check : ∀ (c : Fin 12) (i j : Fin 3),
      let m : Pose := ⟨c, (i.val:ℤ)-1, (j.val:ℤ)-1⟩
      ¬ ∀ t, board 1 (act m (prot t)) := by decide +kernel
  intro h
  obtain ⟨i,j,hm⟩ := pose_finite (h 0)
  rw [hm] at h
  exact check m.code i j h

/-- A tiling on the lattice, with arbitrary finite multiplicity and no
prescribed bound on the shifts. -/
def Fixed (s : ℕ) : Prop := ∃ (k : ℕ) (f : Fin k → Pose)
    (e : Fin k × Fin 6 ≃ {p : Site // board s p}),
    ∀ i j, (e (i,j)).val = act (f i) (prot j)

theorem no_four : ¬ Fixed 4 := by
  rintro ⟨k,f,e,he⟩
  have pos (i) : 0 ≤ score (f i) := by
    apply score_nonneg
    intro t
    rw [← he]
    exact (e (i,t)).property
  have nonneg : 0 ≤ ∑ i, score (f i) := Finset.sum_nonneg (fun i _ => pos i)
  let d := e.trans (chartEquiv 4).symm
  have hc (i : Fin k) (j : Fin 6) : chart 4 (d (i,j)) = act (f i) (prot j) := by
    exact (congrArg Subtype.val ((chartEquiv 4).apply_symm_apply (e (i,j)))).trans (he i j)
  have hsum := d.sum_comp (fun c => weight (chart 4 c))
  rw [weight_sum, Fintype.sum_prod_type] at hsum
  simp only [hc] at hsum
  change (∑ i, score (f i)) = -6 at hsum
  omega

theorem no_single : ¬ Fixed 1 := by
  rintro ⟨k,f,e,he⟩
  obtain ⟨⟨i,j⟩,_⟩ := e.surjective (chartEquiv 1 (0,false,0,0))
  apply no_one (f i)
  intro t
  rw [← he]
  exact (e (i,t)).property

/-- Complete classification within the triangular lattice model. -/
theorem fixed_iff (s : ℕ) : Fixed s ↔ s ≠ 1 ∧ s ≠ 4 := by
  constructor
  · intro h
    exact ⟨by rintro rfl; exact no_single h, by rintro rfl; exact no_four h⟩
  · rintro ⟨h1,h4⟩
    obtain ⟨f,h⟩ := cover_all s h1 h4
    exact ⟨s^2,f,h.exact⟩

/-- The same certificate excludes even fractional exact covers of H₄:
assign each admissible placement a nonnegative coefficient and demand
that the coefficients at every cell sum to one. -/
theorem no_fractional_four {R ι : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] (f : ι → Pose) (w : ι → R)
    (hs : ∀ i t, board 4 (act (f i) (prot t))) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ p, board 4 p →
      (∑ i, ∑ t, if act (f i) (prot t) = p then w i else 0) = 1) : False := by
  let W : Chart 4 → R := fun c => weight (chart 4 c)
  have atCell (i : ι) (t : Fin 6) :
      (∑ c, (if act (f i) (prot t) = chart 4 c then w i else 0) * W c)
        = w i * weight (act (f i) (prot t)) := by
    obtain ⟨d,hd⟩ := chart_surj (hs i t)
    rw [← hd]
    simp only [(chart_inj 4).eq_iff, ite_mul, zero_mul]
    exact Fintype.sum_ite_eq d (fun c => w i * W c)
  have atPose (i : ι) :
      (∑ c, (∑ t, if act (f i) (prot t) = chart 4 c then w i else 0) * W c) =
        w i * score (f i) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [atCell, score, Int.cast_sum, Finset.mul_sum]
  have pos : (0 : R) ≤ ∑ i, w i * score (f i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Int.cast_nonneg (score_nonneg _ (hs i)))
  have he : (∑ c, W c) = ∑ i, w i * score (f i) := by
    calc
      _ = ∑ c, (∑ i, ∑ t, if act (f i) (prot t) = chart 4 c then w i else 0) * W c := by
        apply Fintype.sum_congr
        intro c
        rw [hc _ (chart_board c), one_mul]
      _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Fintype.sum_congr
        intro i
        simpa only [Finset.sum_mul] using atPose i
  rw [← he] at pos
  unfold W at pos
  rw [← Int.cast_sum, weight_sum, Int.cast_nonneg_iff] at pos
  omega

end Poly.HexGrid
