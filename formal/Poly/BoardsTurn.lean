module

public import Poly.BoardsMesh

@[expose] public section

/-! Elementary rotations and coordinate swaps for both board constructions. -/

noncomputable section
namespace Poly.Boards
open Set Hepta Complex
open scoped ComplexConjugate

namespace Mesh

/-- A point in a labeled triangle of the first sector. -/
def value (m n : ℕ) (q : Key) (s : Bool) (p : XY) : ℂ :=
  let w := locate m q s (smallMap q.upper p)
  w.1 + w.2 * root n

theorem place_value (m : ℕ) [NeZero m] {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (q : Key) (s : Bool) (p : XY) :
    place m hn i q s p = root n ^ i.val * value m n q s p := by
  rw [place_apply, secEquiv_apply]
  rfl

theorem conj_root (n : ℕ) : conj (root n) = (root n)⁻¹ :=
  (inv_eq_conj (cis_norm _)).symm

/-- Reflection in the sector bisector swaps the two coordinates. -/
theorem mirror_value (m n : ℕ) (q : Key) (s : Bool) (p : XY) :
    value m n q (!s) p = root n * conj (value m n q s p) := by
  have hr := sec_root_ne n
  cases s <;>
    simp only [value, locate, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, map_add, map_mul, conj_ofReal, conj_root] <;> field_simp <;> ring

theorem half_power {n k : ℕ} (hn : 0 < n) (hk : k * 2 = n) : root n ^ k = -1 := by
  have h := root_primitive hn
  have h2 : (root n ^ k)^2 = 1 := by rw [← pow_mul, hk, h.pow_eq_one]
  exact (sq_eq_one_iff.mp h2).resolve_left
    (h.pow_ne_one_of_pos_of_lt (by omega) (by omega))

theorem previous_power {n : ℕ} (hn : 0 < n) : root n ^ (n-1) = (root n)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel hn]
  exact (root_primitive hn).pow_eq_one

theorem power_mod {n : ℕ} (hn : 0 < n) (k : ℕ) : root n ^ (k % n) = root n ^ k := by
  simpa only [← (root_primitive hn).eq_orderOf] using pow_mod_orderOf (root n) k

end Mesh

def rotate (n k : ℕ) : Iso :=
  (rotation ⟨root n ^ k, by
    change root n ^ k ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_pow, root, cis_norm, one_pow]⟩).toIsometryEquiv

@[simp] theorem rotate_apply (n k : ℕ) (z : ℂ) : rotate n k z = root n ^ k * z := rfl

end Poly.Boards
