module

public import Poly.SignedRouteCDense

@[expose] public section

/-! A two-edge route from the entire source polygon into the small disk.
An isosceles triangle gives two ideal vectors of length t differing by x.
The first label must start in the prescribed layer. The second label
need only end in the same target layer. Choose each independently with
error ≤ ρ/2. The new source is then within ρ of zero and its legal edge
certifies the legality of the shared target as well. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Hepta Complex

private theorem isosceles {x : ℂ} {t : ℝ} (ht : 1 < t) (hx : ‖x‖ ≤ 1) :
    ∃ u : ℂ, ‖u‖ = t ∧ ‖x+u‖ = t := by
  let r := ‖x‖
  let b := Real.sqrt (t^2-(r/2)^2)
  have ht' : 0 ≤ t := by linarith
  have hb : b^2 = t^2-(r/2)^2 := by
    apply Real.sq_sqrt
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by unfold r; positivity)
      (by unfold r; linarith) 2)
  let a : ℂ := ⟨-(r/2),b⟩
  have ha : ‖a‖ = t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) ht',Complex.sq_norm,normSq_apply]
    change -(r/2)*(-(r/2))+b*b = t^2
    linarith
  have ha' : ‖(r:ℂ)+a‖ = t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) ht',Complex.sq_norm,normSq_apply,add_re,add_im,
      ofReal_re,ofReal_im,zero_add]
    change (r+ -(r/2))*(r+ -(r/2))+b*b = t^2
    linarith
  have he : x + a*cis x.arg = ((r:ℂ)+a)*cis x.arg := by
    rw [add_mul,show (r:ℂ)*cis x.arg = x from norm_mul_exp_arg_mul_I x]
  exact ⟨a*cis x.arg,by rw [norm_mul,cis_norm,mul_one,ha],
    by rw [he,norm_mul,cis_norm,mul_one,ha']⟩

variable {n p q : ℕ} [NeZero p] [NeZero q] {G : Graph n p q}

theorem down_two {ρ t : ℝ} (hr : 0 < ρ) (ht : 1 < t)
    (hs : G.Safe ρ)
    (hp : ∀ (c : Fin p) (z : ℂ), ‖z‖ = t →
      ∃ i : Fin n, residue i = c ∧ ‖G.step i-z‖ ≤ ρ/2)
    (hq : ∀ (c : Fin q) (z : ℂ), ‖z‖ = t →
      ∃ i : Fin n, residue i = c ∧ ‖G.step i-z‖ ≤ ρ/2)
    (x : ℂ) (c : Fin p) (hx : x ∈ frame n 1) :
    ∃ (y : ℂ) (d : Fin p), ‖y‖ ≤ ρ ∧ G.Walk {0} 2 (x,.inl c) (y,.inl d) := by
  have hx' : ‖x‖ ≤ 1 := by simpa only [norm_one] using frame_le G.hn one_ne_zero hx
  obtain ⟨u,hu,hu'⟩ := isosceles ht hx'
  obtain ⟨i,hi,hi'⟩ := hp c u hu
  obtain ⟨j,hj,hj'⟩ := hq (residue i) (x+u) hu'
  let y := x+G.step i-G.step j
  have hy : ‖y‖ ≤ ρ := by
    rw [show y = (G.step i-u)-(G.step j-(x+u)) by unfold y; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hback := hs y (by linarith) j
  have hpoint : y+G.step j = x+G.step i := sub_add_cancel _ _
  have hforward : G.legal i x :=
    ⟨hx,by rw [← hpoint]; exact hback.2⟩
  have e₁ : G.Edge {0} (x,G.src i) (x+G.step i,G.dst i) := by
    apply Edge.forward
    rintro _ rfl
    rwa [zero_add]
  have e₂ : G.Edge {0} (y+G.step j,G.dst j) (y,G.src j) := by
    apply Edge.backward
    rintro _ rfl
    rwa [zero_add]
  rw [show G.dst j = G.dst i by rw [dst,dst,hj],hpoint] at e₂
  rw [show G.src i = .inl c by rw [src,hi]] at e₁
  exact ⟨y,residue j,hy,((Walk.nil _).snoc e₁).snoc e₂⟩

end Poly.Signed.Flow.Graph
