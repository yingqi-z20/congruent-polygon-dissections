module

public import Existence.Nine.Assemble
public import Existence.Nine.CellData
public import Existence.Nine.Center
public import Existence.Nine.Descent
public import Existence.Nine.Pair
public import Existence.Nine.Path
public import Existence.Nine.Records
public import Existence.Nine.Weights

/-! A nonagon in twenty-four congruent parts. The certificate fixes
a strictly fractional flow. Exact balance produces a finite polygonal
prototype and twenty-four isometries of the whole prototype. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
open Data

theorem checked_balance : Balance TabV TabW := by
  have hm (c : ℕ) (hc : c < 10522) : Table.wM (TabV c) ≤ 8 :=
    (Fan.shape_spec (cell_shape (cells_ok c hc))).2.1
  exact ⟨cells_ok,
    source_sum cells_ok shape_Wt (fun x _ => mass_Wt x)
      (fun _ hx => sum_Wt hx) (records_src hm),
    target_sum cells_ok shape_Y0 (fun x hx => (mass_Y0 x).trans (split_Y0 hx))
      (fun _ hx => sum_Y0 hx) (records_tgt hm)⟩

theorem paths : pat.PeriodCover D ∧ pat.BoundedPaths D :=
  path_criterion lam_norm ball_P small_route descent checked_balance.incoming_exists

end Existence.Nine

open Existence.Nine in
theorem Poly.nonagon_twentyfour_admits : Poly.Admits 9 24 :=
  assemble paths.1 paths.2 witness checked_balance.weights
