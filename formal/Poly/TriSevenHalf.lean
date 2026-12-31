module

public import Poly.TriSevenHalfCorner

@[expose] public section

/-! A half-turn pair and a non-half-turn pair cannot complete the
central three pieces of a seven-piece dissection. -/
noncomputable section
namespace Poly.TriSeven
open Set Hepta Complex

variable {P : Set ℂ} {a b f d e u z x w : ℂ}

theorem axis (hu : Third u) (ha : z.re = 1/2) (hc : C u z = 0)
    (hx : C u x = 0) (hn : normSq x = 1/3) : x = z ∨ x = -z := by
  have h₁ : B u x = -x.re := by linarith [hu.total x]
  have h₂ := hu.norm_coords x
  rw [h₁,hx,hn] at h₂
  have he : (x.re-1/2)*(x.re+1/2) = 0 := by linarith
  rcases mul_eq_zero.mp he with hh|hh
  · exact Or.inl (hu.same (by linarith) (hx.trans hc.symm))
  · exact Or.inr (hu.same (by rw [neg_re]; linarith) (by rw [C_neg,hx,hc,neg_zero]))

namespace Half
variable (h : Half P a b f d e)
include h

theorem aligned (hu : Third u) (hc : 0 ≤ C u (1+d)) :
    ∃ v : ℂ, (v = 1 ∨ Third v) ∧ (v*a = 1 ∨ v*a = -1) := by
  obtain ⟨ha,hc,hn⟩ := h.sharp hu hc
  have hz := h.hexagon (shifted d h.corner)
  have he := (hex hu hz.1 hz.2).2 ((rot_norm h.aunit _).trans hn)
  have hv : ∃ v : ℂ, (v = 1 ∨ Third v) ∧ C u (v*(a*(1+d))) = 0 := by
    rcases he with hh|hh|hh
    · exact ⟨u,Or.inr hu,by rw [hu.C_rot,hh]⟩
    · exact ⟨u^2,Or.inr hu.square,by rw [hu.C_rot₂,hh]⟩
    · exact ⟨1,Or.inl rfl,by rw [one_mul,hh]⟩
  obtain ⟨v,hv,he⟩ := hv
  have hv' : ‖v‖ = 1 := hv.elim (fun r => r.symm ▸ norm_one) Third.unit
  have hn' : 1+d ≠ 0 := normSq_pos.mp (by rw [hn]; norm_num)
  have hi := axis hu ha hc he ((rot_norm hv' _).trans ((rot_norm h.aunit _).trans hn))
  refine ⟨v,hv,?_⟩
  rcases hi with h₁|h₁
  · exact Or.inl (mul_right_cancel₀ hn' (by rw [mul_assoc,h₁,one_mul]))
  · exact Or.inr (mul_right_cancel₀ hn' (by rw [mul_assoc,h₁,neg_one_mul]))

theorem subset (hu : Third u) (hc : 0 ≤ C u (1+d)) :
    shift d P ⊆ extra P a (-a) b f d e := by
  obtain ⟨v,hv,he⟩ := h.aligned hu hc
  have hr (y : ℂ) (hy : y ∈ extra P a (-a) b f d e) : v*y ∈ extra P a (-a) b f d e := by
    rcases hv with rfl|hw
    · rwa [one_mul]
    · exact h.toPairs.core.rotate hw hy
  intro y hy
  rcases he with h₁|h₁
  · simpa only [← mul_assoc,h₁,one_mul] using hr _ (h.plus (rotated _ hy))
  · simpa only [← mul_assoc,mul_neg,h₁,neg_neg,one_mul] using hr _ (h.minus (rotated _ hy))

theorem contradiction : False := by
  obtain ⟨u,hu,hc⟩ := h.orientation
  have hs := h.subset hu hc
  obtain ⟨ha,hc,hn⟩ := h.sharp hu hc
  have hq : -d = q u := by
    apply hu.same
    · rw [add_re,one_re] at ha
      rw [neg_re,hu.q_re]
      linarith
    · rw [C_add,hu.C_one] at hc
      rw [C_neg,hu.q_C]
      linarith
  have hd : u*(1+d) = d := by
    apply hu.same
    · change B u (1+d) = d.re
      have he := hu.total (1+d)
      rw [ha,hc] at he
      rw [add_re,one_re] at ha
      linarith
    · rw [hu.C_rot,ha]
      rw [C_add,hu.C_one] at hc
      linarith
  have hno : -d ∉ shift d P := by
    intro hx
    have hh := (cone hu h.toPairs.core.sub hx).2
    rw [hq,hu.q_C,hc] at hh
    norm_num at hh
  have h₁ : mark (shift d P) 0 (r u) = 1 := by
    rw [mark_shift,zero_sub,hq,h.side hu]
  have h₂ := h.toPairs.core.exclude hu hu.r_ne (mark_mono hs h₁)
  rw [mul_zero] at h₂
  have h₃ : mark (shift d P) (1+d) (u*r u) = 1 := by
    rw [mark_shift,add_sub_cancel_right,h.apex hu]
  have h₄ : mark (rot a (shift d P)) (a*(1+d)) (a*(u*r u)) = 1 := by
    rw [mark_rot h.aunit,h₃]
  have han := not_zero h.aunit
  have h₅ := (h.toPairs.core.invariant hu (a*(1+d))
    (mul_ne_zero han (mul_ne_zero hu.ne hu.r_ne))).trans (mark_mono h.plus h₄)
  rw [mul_left_comm u a,hd,mul_left_comm u a,← mul_assoc u u,← pow_two] at h₅
  have h₆ := h.toPairs.sum (a*d) (mul_ne_zero han (mul_ne_zero hu.square.ne hu.r_ne))
  have he : normSq (a*d) = normSq (1+d) := by
    rw [rot_norm h.aunit]
    exact (congrArg normSq hd.symm).trans (rot_norm hu.unit _)
  obtain ⟨h₇,h₈⟩ := h.outer_left h.peak he
  have h₉ : a*d ∉ rot (-a) (shift d P) := by
    intro hx
    apply hno
    apply (rot_mem (neg_ne_zero.mpr han)).mp
    rwa [neg_mul_neg]
  rw [h₅,mark_absent (P := rot (-a) (shift d P)) (h.toPairs.regions 1) h₉,
    mark_absent (P := rot b (shift e P)) (h.toPairs.regions 2) h₇,
    mark_absent (P := rot f (shift e P)) (h.toPairs.regions 3) h₈,mark_rot h.aunit,mark_shift,sub_self,h₂] at h₆
  norm_num at h₆

end Half

theorem paired_half {m : ℕ} (hm : 0 < m) (ha : a^m = 1) (hb : b^m = 1)
    (hw : w^m = 1) (hne : d ≠ e) (hw' : w ≠ -1) (hp : Region P) (h₁ : 1 ∈ P) :
    ¬ Tiling T (seven P ![rot a (shift d P),rot (-a) (shift d P),
      rot b (shift e P),rot (b*w) (shift e P)]) := by
  intro ht
  apply Half.contradiction (P := P) (a := a) (b := b) (f := b*w) (d := d) (e := e)
  refine ⟨⟨hp,h₁,ht,hne,6*m,by omega,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [pow_mul,show 6 = 3*2 from rfl,pow_mul,omega_third.cube,one_pow,one_pow]
  · rw [mul_comm,pow_mul,ha,one_pow]
  · rw [pow_mul,Even.neg_pow (by decide : Even 6),← pow_mul,mul_comm,pow_mul,ha,one_pow]
  · rw [mul_comm,pow_mul,hb,one_pow]
  · rw [mul_comm 6 m,pow_mul,mul_pow,hb,hw,one_mul,one_pow]
  · rw [show b+b*w = b*(w+1) by ring]
    exact mul_ne_zero (not_zero (unit_of hm hb)) (mt eq_neg_of_add_eq_zero_left hw')

end Poly.TriSeven
