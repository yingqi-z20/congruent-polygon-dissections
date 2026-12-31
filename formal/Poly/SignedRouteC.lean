module

public import Poly.SignedRouteCSource
public import Poly.SignedRouteD

@[expose] public section

/-! Small-ball safety and access. Every source reaches the ball in
two edges, every target in three. This constant uses the pointwise
walk interface, where the second label can be chosen independently. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Hepta Complex

private theorem safe_of_disks {n p q : ℕ} (G : Graph n p q) {ρ t : ℝ}
    (hG : G.s = (t:ℂ)) (hr : 0 < ρ)
    (hs : 20*ρ < min 1 (min (t-1) (radiusRatio p q-t)))
    (ha : ∀ x : ℂ, ‖x‖ ≤ 1-ρ → x ∈ frame n 1)
    (hb : ∀ x : ℂ, ‖x‖ ≤ radiusRatio p q-ρ → x ∈ frame n (radiusRatio p q)) :
    G.Safe ρ := by
  obtain ⟨h₁,h₂,h₃⟩ := (lt_min_iff.mp hs).imp_right lt_min_iff.mp
  have ht : 0 ≤ t := by linarith
  intro x hx i
  have hi : ‖G.step i‖ = t := by
    rw [step,hG,norm_mul,rot_norm,mul_one,norm_real,Real.norm_of_nonneg ht]
  refine ⟨ha x (by linarith),hb _ ((norm_add_le _ _).trans (by linarith)),?_⟩
  intro h
  have hu := frame_le G.hn one_ne_zero h
  rw [norm_one] at hu
  have hl := norm_sub_le (x+G.step i) x
  rw [add_sub_cancel_left] at hl
  linarith

private theorem access_of_first {n p q : ℕ} [NeZero p] [NeZero q]
    (G : Graph n p q) {ρ : ℝ}
    (hsource : ∀ x c, x ∈ frame n 1 → ∃ (y : ℂ) (d : Fin p),
      ‖y‖ ≤ ρ ∧ G.Walk {0} 2 (x,.inl c) (y,.inl d))
    (hback : ∀ y ∈ annulus n p q, ∀ c : Fin q,
      ∃ i : Fin n, residue i = c ∧ y-G.step i ∈ frame n 1) :
    G.Access ρ 3 := by
  rintro x (c|c) hx
  · obtain ⟨y,d,hy,h⟩ := hsource x c hx
    exact ⟨y,d,2,hy,by decide,h⟩
  obtain ⟨i,hi,hi'⟩ := hback x hx c
  obtain ⟨y,d,hy,h⟩ := hsource _ (residue i) hi'
  have e : G.Edge {0} (x-G.step i+G.step i,G.dst i) (x-G.step i,G.src i) := by
    apply Edge.backward
    rintro _ rfl
    rw [zero_add,legal,sub_add_cancel]
    exact ⟨hi',hx⟩
  rw [sub_add_cancel,show G.dst i = .inr c by rw [dst,hi]] at e
  exact ⟨y,d,3,hy,le_rfl,((Walk.nil _).snoc e).append h⟩

/-- The pointwise route to the small ball has length at most three. -/
theorem access_three (p q : ℕ) [NeZero p] [NeZero q] {t ρ : ℝ}
    (hr : 0 < ρ) (hs : 20*ρ < min 1 (min (t-1) (radiusRatio p q-t)))
    (hd : max (t-1) (radiusRatio p q-t) < 1) :
    ∃ N : ℕ, ∀ {n : ℕ} [NeZero n] (G : Graph n p q),
      G.s = (t:ℂ) → N ≤ n → G.Safe ρ ∧ G.Access ρ 3 := by
  have ht : 1 < t := by linarith [(lt_min_iff.mp (lt_min_iff.mp hs).2).1]
  obtain ⟨d,hd'⟩ := disks (p := p) (q := q) hr
  obtain ⟨b,hb⟩ := first_back (p := p) (q := q) ht (max_lt_iff.mp hd).1 (max_lt_iff.mp hd).2
  obtain ⟨s,hp⟩ := dense_steps (k := p) (zero_lt_one.trans ht) (half_pos hr)
  obtain ⟨r,hq⟩ := dense_steps (k := q) (zero_lt_one.trans ht) (half_pos hr)
  refine ⟨d+b+s+r,?_⟩
  intro n _ G hG hn
  obtain ⟨h₁,h₂⟩ := hd' (n := n) (by omega)
  have safe := safe_of_disks G hG hr hs h₁ h₂
  exact ⟨safe,access_of_first G
    (down_two hr ht safe (hp (by omega) G hG G.hp) (hq (by omega) G hG G.hq))
    (hb (by omega) G hG)⟩

theorem access_routes (p q : ℕ) [NeZero p] [NeZero q] {t ρ : ℝ}
    (hr : 0 < ρ) (hs : 20*ρ < min 1 (min (t-1) (radiusRatio p q-t)))
    (hd : max (t-1) (radiusRatio p q-t) < 1) :
    ∃ N L : ℕ, ∀ {n : ℕ} [NeZero n] (G : Graph n p q),
      G.s = (t:ℂ) → N ≤ n → G.Safe ρ ∧ G.Access ρ L := by
  obtain ⟨N,hN⟩ := access_three p q hr hs hd
  exact ⟨N,3,hN⟩

end Poly.Signed.Flow.Graph
