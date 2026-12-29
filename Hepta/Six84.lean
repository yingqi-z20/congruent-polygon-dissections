module
public import Hepta.Catalog84
public import Hepta.Profile84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

def part (i : ℕ) := (List.range 6).all fun j => audit (6*i+j)

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem block0 : part 0 = true := by decide +kernel
theorem block1 : part 1 = true := by decide +kernel
theorem block2 : part 2 = true := by decide +kernel
theorem block3 : part 3 = true := by decide +kernel
theorem block4 : part 4 = true := by decide +kernel
theorem block5 : part 5 = true := by decide +kernel
theorem block6 : part 6 = true := by decide +kernel

theorem table (i j k : Fin 42) :
    Trio.check ⟨2*i.val+1,2*j.val+1,2*k.val+1⟩ = true := by
  have h : ∀ r < 7, part r = true := by
    intro r hr
    interval_cases r 
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
  have he := List.all_eq_true.mp (h (i.val/6) (by omega)) (i.val%6)
    (List.mem_range.mpr (Nat.mod_lt i.val (by decide)))
  change audit (6*(i.val/6)+i.val%6) = true at he
  rw [Nat.div_add_mod] at he
  exact List.all_eq_true.mp (List.all_eq_true.mp he _ (List.mem_range.mpr j.isLt)) _
    (List.mem_range.mpr k.isLt)

end Hepta.Q84

