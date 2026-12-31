module

public import Poly.TriSevenCenter

@[expose] public section

/-! Coordinate certificates for the regular hexagon and for the
60-degree cone with apex at the shifted corner. -/
noncomputable section
namespace Poly.TriSeven
open Set Hepta Complex

variable {P V : Set ℂ} {u x y z d : ℂ}

private theorem hex_numbers {a b c n : ℝ} (hs : a+b+c = 0)
    (hn : 3*n = 2*(a^2+b^2+c^2)) (ha : -1/2 ≤ a) (ha' : a ≤ 1/2) (hb : 0 ≤ b*c) :
    n ≤ 1/3 ∧ (n = 1/3 → b = 0 ∨ c = 0) := by
  have h₁ : 3*n = 4*(a^2 - b*c) := by linear_combination hn + 2*(b+c-a)*hs
  have h₂ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
  constructor
  · linarith
  · intro he
    exact mul_eq_zero.mp (by linarith : b*c = 0)

theorem hex (h : Third u) (hx : x ∈ T) (hx' : -x ∈ T) :
    normSq x ≤ 1/3 ∧ (normSq x = 1/3 → x.re = 0 ∨ B u x = 0 ∨ C u x = 0) := by
  obtain ⟨ha,hb,hc⟩ := (h.mem x).mp hx
  obtain ⟨ha',hb',hc'⟩ := (h.mem _).mp hx'
  rw [neg_re] at ha'
  rw [B_neg] at hb'
  rw [C_neg] at hc'
  have hs : 0 ≤ B u x*C u x ∨ 0 ≤ C u x*x.re ∨ 0 ≤ x.re*B u x := by
    rcases le_total 0 (B u x) with hp|hp <;> rcases le_total 0 (C u x) with hq|hq <;>
      rcases le_total 0 x.re with hr|hr <;>
      first | exact Or.inl (mul_nonneg hp hq)
            | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hp hq)
            | exact Or.inr (Or.inl (mul_nonneg hq hr))
            | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hq hr))
            | exact Or.inr (Or.inr (mul_nonneg hr hp))
            | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hr hp))
  rcases hs with h₀|h₀|h₀
  · obtain ⟨hl,he⟩ := hex_numbers (h.total x) (h.norm_coords x) ha (by linarith) h₀
    exact ⟨hl,fun e => Or.inr (he e)⟩
  · obtain ⟨hl,he⟩ := hex_numbers (n := normSq x) (by linarith [h.total x])
      (by linarith [h.norm_coords x]) hb (by linarith) h₀
    exact ⟨hl,fun e => (he e).elim (fun r => Or.inr (Or.inr r)) Or.inl⟩
  · obtain ⟨hl,he⟩ := hex_numbers (n := normSq x) (by linarith [h.total x])
      (by linarith [h.norm_coords x]) hc (by linarith) h₀
    exact ⟨hl,fun e => (he e).elim Or.inl (fun r => Or.inr (Or.inl r))⟩

def Cone (u z x : ℂ) : Prop := B u z ≤ B u x ∧ C u z ≤ C u x

theorem cone (h : Third u) (hs : P ⊆ T) (hx : x ∈ shift d P) : Cone u (1+d) x := by
  obtain ⟨_,hb,hc⟩ := (h.mem _).mp (hs (shift_mem hx))
  rw [B_sub] at hb
  rw [C_sub] at hc
  rw [Cone,B_add,C_add,h.B_one,h.C_one]
  exact ⟨by linarith,by linarith⟩

theorem cone_bound (h : Third u) (hx : Cone u z x) (hy : Cone u z (u*x)) :
    normSq x ≤ normSq z := by
  obtain ⟨hp,hq⟩ := hx
  obtain ⟨hr,hs⟩ := hy
  rw [Third.B_rot] at hr
  rw [h.C_rot] at hs
  have he : 3*(normSq z - normSq x) = 4*((B u x-B u z)*(C u x-B u z) +
      (B u x-B u z)*(x.re-C u z) + (C u x-C u z)*(x.re-C u z)) := by
    linear_combination h.norm_coords z - h.norm_coords x + 2*(z.re-B u z-C u z)*h.total z -
      2*(x.re+B u x+C u x-2*B u z-2*C u z)*h.total x
  linarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hs),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hs)]

theorem no_full_rotation (h : Third u) (hv : normSq (x+d) < normSq x)
    (hw : normSq (u*x+d) < normSq x) (ht : normSq (u^2*x+d) < normSq x) : False := by
  have he : (x*(starRingEnd ℂ) d).re + (u*x*(starRingEnd ℂ) d).re + (u^2*x*(starRingEnd ℂ) d).re = 0 := by
    rw [← add_re,← add_re,← add_mul,← add_mul,
      show x+u*x+u^2*x = 0 by linear_combination x*h.eqn,zero_mul,zero_re]
  rw [normSq_add] at hv hw ht
  rw [rot_norm h.unit] at hw
  rw [rot_norm h.square.unit] at ht
  linarith [normSq_nonneg d]

end Poly.TriSeven
