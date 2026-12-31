module

public import Poly.OctRankCong

@[expose] public section

/-! A given change of score determines a central involution. Taking a
reference path produces one such element for each sweep direction. -/

namespace Poly.HexStrip.Rows.Oct

variable {h : W → F}

private theorem central_of_shift {z : (WordQuot h)ˣ} {d : F} (e : Shift (↑z : WordQuot h) 1 d)
    (u : (WordQuot h)ˣ) : Commute z u := by
  have a : Shift (↑z * ↑u) (↑u : WordQuot h) d := by simpa using e.right (↑u : WordQuot h)
  have b : Shift (↑u * ↑z) (↑u : WordQuot h) d := by simpa using e.left (↑u : WordQuot h)
  exact Units.ext (a.same b)

private theorem invol_of_shift {z : (WordQuot h)ˣ} {d : F} (e : Shift (↑z : WordQuot h) 1 d) :
    z * z = 1 := by
  have a : Shift (↑z * ↑z) (↑z : WordQuot h) d := by simpa using e.right (↑z : WordQuot h)
  exact Units.ext (a.same e.symm)

private theorem reference {u v : (WordQuot h)ˣ} {d : F} (e : Shift (↑u : WordQuot h) ↑v d) :
    Shift (↑(u * v⁻¹) : WordQuot h) 1 d := by
  simpa [Units.val_mul] using e.right (↑(v⁻¹) : WordQuot h)

private theorem swap_of_shift {u v z : (WordQuot h)ˣ} {d : F}
    (e : Shift (↑u : WordQuot h) ↑v d) (t : Shift (↑z : WordQuot h) 1 d) : u = z * v := by
  have a : Shift (↑z * ↑v) (↑v : WordQuot h) d := by simpa using t.right (↑v : WordQuot h)
  exact Units.ext (e.same a)

theorem ready_relations {a b : Bool} {θ : ℕ → F} {w : W} (hw : Ready a b θ w) :
    ∃ z, Relations (generator (testForm_bound a b θ)) z w := by
  let g := generator (testForm_bound a b θ)
  let t (i : Dir) := pathWord g w i false false
  let z (i : Dir) := (g i * t i) * (t i * g i)⁻¹
  have e (i : Dir) : Shift (↑(z i) : WordQuot (testForm a b θ)) 1 (residual a b θ i) :=
    reference (ready_shift hw i false false)
  refine ⟨z, fun i => central_of_shift (e i), fun i => invol_of_shift (e i), ?_⟩
  intro i f r
  rw [mul_assoc (z i)]
  exact swap_of_shift (ready_shift hw i f r) (e i)

private theorem undo_path {G : Type} [Group G] (g : Dir → G) (w : W) (i : Dir)
    (f r x y : Bool) :
    pathWord g (twist w f r) i (f ^^ x) (r ^^ y) = pathWord g w i x y := by
  cases f <;> cases r <;> cases x <;> cases y <;>
    simp [twist, pathWord, stepWord, List.map_map, Function.comp_def] <;> rfl

theorem undo {G : Type} [Group G] {g z : Dir → G} {w : W} {f r : Bool}
    (e : Relations g z (twist w f r)) : Relations g z w := by
  refine ⟨e.central, e.invol, ?_⟩
  intro i x y
  simpa only [undo_path] using e.swap i (f ^^ x) (r ^^ y)

end Poly.HexStrip.Rows.Oct
