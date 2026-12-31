module

public import Poly.OctBoundaryFlux
public import Poly.OctBoundarySteps

@[expose] public section

/-! Cancellation of the interior sweeps. On a strip the oriented sum
is the difference between going across first and going across last. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta
variable {k m : ℕ} {B : Type} [AddCommGroup B] (R : Rows 4 k m) (W : Dir → ℂ → B)

def acrossInc (s : Fin k) (n : ℕ) : B :=
  W (R.axis s) (R.vertex s n + R.sweep s) - W (R.axis s) (R.vertex s n)

def legInc (s : Fin k) (v : ℕ → ℂ) (l : Fin m) : B :=
  W (R.A.V (s,l)) (v (l.val+1)) - W (R.A.V (s,l)) (v l.val)

def upper (s : Fin k) (n : ℕ) : ℂ := R.vertex s n + R.sweep s

def stripInc (s : Fin k) : B :=
  (acrossInc R W s 0 + ∑ l, legInc R W s (upper R s) l) -
    ((∑ l, legInc R W s (R.vertex s) l) + acrossInc R W s m)

def rowSign (s : Fin k) : ℤ := eps (height (R.T.u (s,R.first)) (R.T.v (s,R.first)))

theorem rowSign_eq (s : Fin k) (l : Fin m) :
    eps (height (R.T.u (s,l)) (R.T.v (s,l))) = rowSign R s := by
  apply Int.cast_injective (α := ℝ)
  rw [rowSign,eps_cast,eps_cast,R.same_polarity]

theorem cell_total (s : Fin k) (l : Fin m) :
    ∑ i, flux (R.T.tile (s,l)) (edge i) (W i) =
      rowSign R s • ((acrossInc R W s l.val - acrossInc R W s (l.val+1)) +
        (legInc R W s (upper R s) l - legInc R W s (R.vertex s) l)) := by
  have hu : height (edge (R.axis s)) (R.T.u (s,l)) = 0 :=
    (R.A.height_u R.hn _ _).mpr (R.hu _ _).symm
  have hv : height (edge (R.A.V (s,l))) (R.T.v (s,l)) = 0 :=
    (R.A.height_v R.hn _ _).mpr rfl
  have hz : ∀ i ∈ Finset.univ, i ∉ ({R.axis s,R.A.V (s,l)} : Finset Dir) →
      flux (R.T.tile (s,l)) (edge i) (W i) = 0 := by
    intro i _ h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have e : height (edge i) (R.T.u (s,l)) ≠ 0 := by rw [Ne,R.A.height_u R.hn,R.hu]; exact h.1
    have e' : height (edge i) (R.T.v (s,l)) ≠ 0 := by rw [Ne,R.A.height_v R.hn]; exact h.2
    simp [flux,Paving.tile,para_tip_zero (R.T.cell (s,l)).body (edge_ne R.hn i) e e']
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,Finset.sum_pair (R.leg_ne s l),
    Paving.tile,flux_main _ (R.T.hu _) (R.T.hv _) (edge_ne R.hn _) hu,
    flux_other _ (R.T.hu _) (R.T.hv _) (edge_ne R.hn _) hv,rowSign_eq,← smul_add]
  simp only [acrossInc,legInc,upper,R.vertex_at,R.vertex_next,
    show R.T.u (s,l) = R.sweep s from R.same s l _]

theorem strip_total (s : Fin k) :
    (∑ l, ∑ i, flux (R.T.tile (s,l)) (edge i) (W i)) = rowSign R s • stripInc R W s := by
  simp only [cell_total,← Finset.smul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,stripInc]
  have he := Finset.sum_range_sub' (acrossInc R W s) m
  rw [← Fin.sum_univ_eq_sum_range,Finset.sum_sub_distrib] at he
  rw [he]
  congr 1
  abel

def frontInc (W : Dir → ℂ → B) (i : Dir) : B :=
  W i (root 8 ^ (i.val+1)) - W i (root 8 ^ i.val)

def backInc (W : Dir → ℂ → B) (i : Dir) : B :=
  W i (-(root 8 ^ (i.val+1))) - W i (-(root 8 ^ i.val))

theorem boundary_total :
    (∑ i, (frontInc W i + backInc W i)) = ∑ s, rowSign R s • stripInc R W s := by
  have h (i : Dir) : frontInc W i + backInc W i =
      ∑ t, flux (R.T.tile t) (edge i) (W i) :=
    (flux_sides R.T R.hn i (W i)).symm.trans (sum_flux R.T (edge_ne R.hn i) (W i)).symm
  simp only [h]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => strip_total R W s

end Poly.HexStrip.Rows.Oct
