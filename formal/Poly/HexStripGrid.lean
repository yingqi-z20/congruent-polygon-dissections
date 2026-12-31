module

public import Poly.HexStripNormalize

@[expose] public section

/-! Integer scale for the octagon. We multiply side-normalized
coordinates by the least common multiple of the two denominators. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta HexArrows

variable {k m : ℕ} {R : Rows 4 k m}

namespace PerpData
variable (D : R.PerpData)

theorem gpos : 0 < D.g := Nat.gcd_pos_of_pos_left _ D.hp

theorem gH : D.H * D.g = D.q := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
theorem gL : D.L * D.g = D.p := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
theorem Hpos : 0 < D.H := Nat.pos_of_mul_pos_right (D.gH.trans_gt D.hq)
theorem Lpos : 0 < D.L := Nat.pos_of_mul_pos_right (D.gL.trans_gt D.hp)

theorem side_eq : D.M = D.H * D.L * D.g := by
  apply Nat.mul_left_cancel D.gpos
  calc
    _ = D.p * D.q := Nat.gcd_mul_lcm ..
    _ = _ := by rw [← D.gH,← D.gL]; ring

theorem width_eq : (D.M:ℝ) * R.w = D.H := by
  have e : D.M = D.H * D.p := by rw [D.side_eq,mul_assoc,D.gL]
  have := D.hp
  rw [D.width,e,Nat.cast_mul]
  field_simp

theorem trace_eq : (D.M:ℝ) * R.span 2 = D.L := by
  have e : D.M = D.L * D.q := by rw [D.side_eq,mul_comm D.H,mul_assoc,D.gH]
  have := D.hq
  rw [← D.r_eq,D.trace,e,Nat.cast_mul]
  field_simp

theorem pop_pair (i : Dir) : R.pop i + R.pop (i+2) = D.H*D.L*D.g^2 := by
  rw [← D.r_eq,D.pop_total,← D.gH,← D.gL]
  ring

theorem f_eq : D.f = D.H * D.L := mul_comm ..

theorem k_eq : k = 2*(D.H*D.L*D.g^2) := by
  have h := D.prod
  rw [← D.factor,D.f_eq] at h
  omega

theorem next_mem (red : R.Reduced) (s : Fin k) (l : Fin m) (j : Dir) :
    R.X (R.T.p (s,l) + R.T.v (s,l)) j ∈ grid D.M := by
  by_cases h : l.val+1 < m
  · rw [← R.link s l.val h]
    exact D.vertices red s _ j
  · have hl : l = R.last := Fin.ext (by simp only [last]; omega)
    rw [hl]
    exact D.end_mem red s j

theorem int_leg (red : R.Reduced) (l : Fin m) : R.L l ∈ grid D.M := by
  let s : Fin k := ⟨0,R.hk⟩
  let i := R.A.V (s,l)
  have h := D.next_mem red s l i
  unfold X Paving.lift at h
  rw [Paving.Coord.snd,R.A.delta_v R.hn,ite_eq_left rfl] at h
  have hb := ((grid D.M).add_mem_cancel_left (D.vertices red s l i)).mp h
  rw [← show |R.A.b (s,l)| = R.L l from R.length _]
  rcases le_total 0 (R.A.b (s,l)) with hh|hh
  · rw [abs_of_nonneg hh]; exact hb
  · rw [abs_of_nonpos hh]; exact (grid D.M).neg_mem hb

theorem leg_lengths (red : R.Reduced) :
    ∃ a : Fin m → ℕ, (∀ l, 0 < a l) ∧ ∀ l, D.M * R.L l = (a l : ℝ) := by
  have hh (l) : ∃ a : ℕ, 0 < a ∧ D.M * R.L l = (a:ℝ) := by
    obtain ⟨z,hz⟩ := D.int_leg red l
    have hp : 0 < (z:ℝ) := hz ▸ mul_pos (Nat.cast_pos.mpr D.Mpos) (R.lpos l)
    have h : 0 < z := by exact_mod_cast hp
    exact ⟨z.toNat,by omega,by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg h.le).symm⟩
  choose a ha he using hh
  exact ⟨a,ha,he⟩

end PerpData

/-- A reduced representation at integer scale. H is the sweep width
and L is the total perpendicular trace length. -/
structure Lattice (D : R.PerpData) where
  red : R.Reduced
  a : Fin m → ℕ
  apos : ∀ l, 0 < a l
  lengths : ∀ l, D.M * R.L l = (a l : ℝ)

theorem PerpData.lattice (D : R.PerpData) (red : R.Reduced) : Nonempty (Lattice D) := by
  obtain ⟨a,h,e⟩ := D.leg_lengths red
  exact ⟨⟨red,a,h,e⟩⟩

namespace Lattice
variable {D : R.PerpData} (B : Lattice D)

def total (i : Dir) := ∑ l, if R.offset l = i then B.a l else 0

theorem total_eq (i : Dir) : (D.M:ℝ) * R.span i = B.total i := by
  simp [total,span,Finset.mul_sum,mul_ite,B.lengths]

theorem perp : B.total 2 = D.L := by
  exact_mod_cast (B.total_eq 2).symm.trans D.trace_eq

theorem adj : B.total 1 + B.total 3 = 2 * D.L := by
  have he : R.span 1 + R.span 3 = 2 * R.span 2 :=
    R.span_total (r := 1) (t := 2) (by decide) (by decide) (by decide)
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [← B.total_eq,← B.total_eq,← mul_add,he,mul_left_comm,D.trace_eq]

theorem amount (s : Fin k) (i : Dir) :
    (D.M:ℝ) * R.amount s i =
      if R.flip s then (B.total (-(i-R.axis s)) : ℝ) else B.total (i-R.axis s) := by
  rw [R.amount_eq,mul_ite,B.total_eq,B.total_eq]

end Lattice
end Poly.HexStrip.Rows

namespace Poly.HexStrip

/-- A shortest strip representation has integral leg lengths, sweep
width and lifted vertices after scaling to the common denominator. -/
theorem StripDissection.octagon_lattice {k : ℕ} (h : StripDissection 8 k) :
    ∃ (m : ℕ) (R : Rows 4 k m) (D : R.PerpData), Nonempty (Rows.Lattice D) := by
  obtain ⟨m,R,red⟩ := h.reduced
  obtain ⟨D⟩ := R.parameters (by decide)
  exact ⟨m,R,D,D.lattice red⟩

end Poly.HexStrip
