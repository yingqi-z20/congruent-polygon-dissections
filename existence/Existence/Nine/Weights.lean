module

public import Existence.Nine.Model
public import Existence.Nine.Cells
public import Existence.Nine.CoverSum

/-! Read a fractional flow from the two multiplicity identities.
All sums stay integral until the last normalization. A positive entry
cannot land outside the target, since the incoming sum there is zero.
Conversely the individual zero certificates rule out all legal zeros. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
open Table Finset Rounding
open scoped Classical

structure Balance (V W : ℕ → ℕ) : Prop where
  cells : ∀ c < 10522, cellOK 24576 (V c) (W c) = true
  out : ∀ x ∈ D, (∑ c ∈ range 10522, ∑ h : H, mass (V c) (gf h⁻¹ x)) = ind P x
  input : ∀ y ∈ D, (∑ c ∈ range 10522, ∑ i : H, ∑ h : H,
      (wA (W c) (idx (h⁻¹ * i)) : ℤ) * mass (V c) (gf h⁻¹ (y - gf i vv))) =
        24576 * ind Y y

def amount (V W : ℕ → ℕ) (i : H) (x : ℂ) : ℤ :=
  ∑ c ∈ range 10522, ∑ h : H,
    (wA (W c) (idx (h⁻¹ * i)) : ℤ) * mass (V c) (gf h⁻¹ x)

def weight (V W : ℕ → ℕ) (i : H) (x : ℂ) : ℝ := (amount V W i x : ℝ) / 24576

namespace Balance
variable {V W : ℕ → ℕ} (b : Balance V W)

private theorem mass_nn (v : ℕ) (x : ℂ) : 0 ≤ mass v x := by
  apply sum_nonneg
  intro k _
  unfold ind
  split <;> decide

theorem nonneg (i : H) (x : ℂ) : 0 ≤ amount V W i x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (mass_nn _ _)

private theorem one_layer (h : H) (s : ZMod 3) {v w : ℕ} (hc : cellOK 24576 v w = true)
    (m : ℤ) :
    (∑ i : H, if pat.src i = s then (wA w (idx (h⁻¹ * i)) : ℤ) * m else 0) = 24576*m := by
  have e : (∑ j : H, if j • (0 : ZMod 3) = h⁻¹ • s then (wA w (idx j) : ℤ) else 0) =
      24576 := by exact_mod_cast cell_sum hc (h⁻¹ • s)
  rw [← e, sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun i => ?_
  have he : (h⁻¹ * i) • (0 : ZMod 3) = h⁻¹ • s ↔ pat.src i = s := by
    rw [mul_smul, (MulAction.injective h⁻¹).eq_iff]
    rfl
  simp only [Equiv.coe_mulLeft, he, ite_mul, zero_mul]

include b

theorem outgoing (s : ZMod 3) {x : ℂ} (hd : x ∈ D) :
    (∑ i : H, if pat.src i = s then amount V W i x else 0) = 24576 * ind P x := by
  rw [← b.out x hd, mul_sum]
  unfold amount
  simp_rw [Finset.ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun h _ => one_layer h s (b.cells c (mem_range.mp hc)) _

theorem incoming {y : ℂ} (hd : y ∈ D) :
    (∑ i : H, amount V W i (y - gf i vv)) = 24576 * ind Y y := by
  unfold amount
  rw [sum_comm]
  exact b.input y hd

theorem upper (i : H) {x : ℂ} (hd : x ∈ D) :
    amount V W i x ≤ 24575 * ind P x := by
  rw [← b.out x hd, mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [mul_sum]
  refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_right ?_ (mass_nn _ _)
  have := cell_lt (b.cells c (mem_range.mp hc)) (h⁻¹ * i)
  omega

theorem illegal (i : H) {x : ℂ} (hd : x ∈ D) (hi : x ∉ pat.legal i) :
    amount V W i x = 0 := by
  refine le_antisymm ?_ (nonneg _ _)
  by_cases hx : x ∈ P
  · have hy : x + gf i vv ∉ Y := fun h => hi ⟨hx,h⟩
    have ht := b.incoming (add_D hd (gf_mem i vv_mem))
    have h := single_le_sum (s := univ) (f := fun j : H => amount V W j (x + gf i vv - gf j vv))
      (fun j _ => nonneg _ _) (mem_univ i)
    rw [add_sub_cancel_right, ht, ind, ite_eq_right hy, mul_zero] at h
    exact h
  · simpa only [ind, ite_eq_right hx, mul_zero] using b.upper i hd

theorem positive (i : H) {x : ℂ} (hd : x ∈ D) (hi : x ∈ pat.legal i) :
    0 < amount V W i x := by
  have hx : x ∈ P := hi.1
  have hy : x + gf i vv ∈ Y := hi.2
  have hl : ind P x ≤ amount V W i x := by
    rw [← b.out x hd]
    refine sum_le_sum fun c hc => sum_le_sum fun h _ => ?_
    by_cases hm : 0 < mass (V c) (gf h⁻¹ x)
    · have hw : wA (W c) (idx (h⁻¹ * i)) ≠ 0 := by
        intro hw
        have hn := zero_illegal (cell_zero (b.cells c (mem_range.mp hc)) _ hw)
          ((gf_D h⁻¹ x).mpr hd) hm
        rw [label_eval, gf_mul, ← gf_add, gf_Y] at hn
        exact hn hy
      exact le_mul_of_one_le_left hm.le (by omega)
    · have he := le_antisymm (not_lt.mp hm) (mass_nn _ _)
      rw [he, mul_zero]
  rw [ind, ite_eq_left hx] at hl
  exact lt_of_lt_of_le (by decide : (0:ℤ) < 1) hl

theorem incoming_exists (y : ℂ) (hd : y ∈ D) (hy : y ∈ Y) :
    ∃ i : H, y - gf i vv ∈ P := by
  by_contra! h
  have he := b.incoming hd
  have h0 (i : H) : amount V W i (y - gf i vv) = 0 :=
    b.illegal i (sub_D hd (gf_mem i vv_mem)) (fun hh => h i hh.1)
  simp only [h0, sum_const_zero, ind, ite_eq_left hy] at he
  norm_num at he

omit b in
private theorem pw_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℤ)
    (h : ∀ i, Piecewise D (f i)) : Piecewise D (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using pw_const (D := D) (0 : ℤ)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).map₂ ih (· + ·)

omit b in
private theorem pw_mass (v : ℕ) : Piecewise D (mass v) := by
  unfold mass
  refine pw_int_sum _ (fun j x => ind (Poly.Winding.tri (point v 0)
    (point v (j+1)) (point v (j+2))) x) fun j => ?_
  exact (pw_hull (D := D) (V := {point v 0, point v (j+1), point v (j+2)})
    (by simp)).map (fun p => if p then (1:ℤ) else 0)

omit b in
theorem tests (V W : ℕ → ℕ) (i : H) : Piecewise D (amount V W i) := by
  unfold amount
  refine pw_int_sum _ (fun c x => ∑ h : H, (wA (W c) (idx (h⁻¹ * i)) : ℤ) *
    mass (V c) (gf h⁻¹ x)) fun c => ?_
  refine pw_int_sum _ (fun h x => (wA (W c) (idx (h⁻¹ * i)) : ℤ) *
    mass (V c) (gf h⁻¹ x)) fun h => ?_
  have hp : Piecewise D (fun x => mass (V c) (gf h⁻¹ x)) := by
    simp_rw [← g_apply]
    exact (pw_mass (V c)).comp_affine (g h⁻¹).toLinearEquiv.toLinearMap.toAffineMap
      (fun x hx => (sym.stable h⁻¹ x).mpr hx)
  exact hp.map (fun n => (wA (W c) (idx (h⁻¹ * i)) : ℤ) * n)

theorem legal (i : H) : Piecewise D (fun x => x ∈ pat.legal i) := by
  have he (x : ℂ) (hd : x ∈ D) : x ∈ pat.legal i ↔ 0 < amount V W i x := by
    refine ⟨b.positive i hd, fun h => by_contra fun hn => ?_⟩
    rw [b.illegal i hd hn] at h
    exact lt_irrefl _ h
  obtain ⟨s,hs⟩ := tests V W i
  exact ⟨s,fun x hx y hy h => propext (by dsimp only; rw [he x hx, he y hy, hs x hx y hy h])⟩

theorem unit : pat.UnitFlow D (weight V W) := by
  constructor
  · intro i x hd hi
    rw [weight, b.illegal i hd hi, Int.cast_zero, zero_div]
  · intro s x hd hp
    have h := b.outgoing s hd
    rw [ind, ite_eq_left (show x ∈ P from hp), mul_one] at h
    have hc : (∑ i : H, if pat.src i = s then (amount V W i x : ℝ) else 0) = 24576 := by
      exact_mod_cast h
    rw [← div_self (by norm_num : (24576:ℝ) ≠ 0)]
    conv_rhs => lhs; rw [← hc]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp [weight]
  · rintro ⟨⟩ y hd hy
    have h := b.incoming hd
    rw [ind, ite_eq_left (show y ∈ Y from hy), mul_one] at h
    have hc : (∑ i : H, (amount V W i (y - gf i vv) : ℝ)) = 24576 := by
      exact_mod_cast h
    simp only [ite_true, weight, ← sum_div]
    change (∑ i : H, (amount V W i (y - gf i vv) : ℝ)) / 24576 = 1
    rw [hc]
    norm_num

theorem weights : Pattern.Symmetry.Weights pat D (weight V W) := by
  refine ⟨b.legal, b.unit, fun i => (tests V W i).map (fun a => (a:ℝ) / 24576), ?_⟩
  intro i x hd hi
  have hu := b.upper i hd
  rw [ind, ite_eq_left (show x ∈ P from hi.1), mul_one] at hu
  refine ⟨div_pos (by exact_mod_cast b.positive i hd hi) (by norm_num), ?_⟩
  rw [weight, div_lt_one (by norm_num : (0:ℝ) < 24576)]
  exact_mod_cast (show amount V W i x < 24576 by omega)

end Balance
end Existence.Nine
