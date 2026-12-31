module

public import Poly.OctRankRelations
public import Poly.OctRankOuter
public import Poly.OctRankProfile

@[expose] public section

/-! The noncommutative obstruction for the odd-width octagon case. -/

namespace Poly.HexStrip.Rows

open Oct

private theorem generator_power {h : W → F} (hh : Bound 5 h) (i : Dir) (N : ℕ) :
    (↑(generator hh i ^ N) : WordQuot h) = imageP h (Oct.side N i) := by
  induction N with
  | zero => rw [pow_zero]; rfl
  | succ N ih =>
    rw [pow_succ', Units.val_mul, ih]
    rfl

theorem word_witness (w : List Dir) (hw : Profile w) :
    ∃ (G : Type) (_ : Group G) (g z : Dir → G), Relations g z w ∧
      ∀ N : ℕ, N % 4 = 2 → ¬ squareWord g N := by
  obtain ⟨f,r,a,b,θ,hθ,hc,hs⟩ := normal_exists w hw
  have h := testForm_bound a b θ
  have e : Ready a b θ (twist w f r) := ⟨hθ,hc,hs⟩
  obtain ⟨z,hz⟩ := ready_relations e
  refine ⟨(WordQuot (testForm a b θ))ˣ, inferInstance, generator h, z, undo hz, ?_⟩
  intro N hN he
  have eq := congrArg (fun x : (WordQuot (testForm a b θ))ˣ => (x : WordQuot (testForm a b θ))) he
  simp only [Units.val_mul, generator_power, ← imageP_append] at eq
  exact outer_ne a b θ hθ N hN (congrArg (wordValue (testForm a b θ)) eq)

end Poly.HexStrip.Rows
