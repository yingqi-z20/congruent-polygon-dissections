module

public import Poly.SignedFlowGrid

@[expose] public section

/-! The signed flow conclusion of families/有符号分割.md §§3–4.
Only the two short path families of the referenced torus lemma are
inputs. The folding displacement, choice complexity and all auxiliary
translations are handled here. -/

noncomputable section
namespace Poly.Signed
open Set Complex Hepta Flow

/-- If the reference paths have a common length bound R, the number of
indicator terms and the pointwise magnitude of each direction have a
common polynomial bound in n. The exponent does not depend on the graph
or on the choices of the paths. -/
def Routed (m p q : ℕ) [NeZero p] [NeZero q] (s : ℂ) : Prop :=
  ∀ R : ℕ, ∃ B : ℕ, ∀ {n : ℕ} (G : Graph n p q), G.s = s → m ∣ n →
    G.Routes R → ∃ f, Solution G (n^B) f

variable {m p q : ℕ} [NeZero p] [NeZero q] {s : ℂ}

theorem UniformAnnulus.routed (h : UniformAnnulus m p q s)
    (hm : 0 < m) (hd : 4 ∣ m) (ha : small q ∈ lattice m s) :
    Routed m p q s := by
  obtain ⟨M,_,hM⟩ := h.integer_flow
  obtain ⟨k,hk⟩ := nearby (NeZero.pos q) ha hm hd M
  intro R
  obtain ⟨B,hB⟩ := hM k R
  refine ⟨B,?_⟩
  intro n G hs hn H
  let _ : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 3) G.hn).ne'⟩
  exact hB n G hs hn ⟨H,hk G hs hn⟩

theorem route_at (p q : ℕ) [NeZero p] [NeZero q] {a b : ℤ} (ha : 0 < param a b) :
    Routed (conductor p q) p q (stepSize q a b : ℂ) := by
  have hq := NeZero.pos q
  apply (uniform_at p hq ha).routed (conductor_pos p hq)
  · exact dvd_trans (by decide : 4 ∣ 8) (Nat.dvd_mul_right _ _)
  · rw [stepSize,ofReal_inv,ofReal_mul,ofReal_mul,ofReal_natCast,ofReal_ofNat]
    exact small_mem (param_mem_conductor p hq _ _) (ofReal_ne_zero.mpr ha.ne') q

theorem route_near (p q : ℕ) [NeZero p] [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < param a b ∧ 0 < stepSize q a b ∧
      |stepSize q a b - (1 + radiusRatio p q)/2| < ε ∧
      Routed (conductor p q) p q (stepSize q a b : ℂ) := by
  obtain ⟨a,b,ha,ht,he,_⟩ := uniform_near p (NeZero.pos q) hε
  exact ⟨a,b,ha,ht,he,route_at p q ha⟩

/-- The scale can simultaneously be taken arbitrarily close to the
midpoint and in the strict range used by the torus construction. -/
theorem signed_flow (p q : ℕ) [NeZero p] [NeZero q] (hr : radiusRatio p q < 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, let t := stepSize q a b
      0 < param a b ∧ 1 < t ∧ t < radiusRatio p q ∧ max (t-1) (radiusRatio p q-t) < 1 ∧
      |t - (1+radiusRatio p q)/2| < ε ∧ Routed (conductor p q) p q (t:ℂ) := by
  have hl : 1 < radiusRatio p q := by
    have hv : (0:ℝ) < (p:ℝ)/q :=
      div_pos (by exact_mod_cast NeZero.pos p) (by exact_mod_cast NeZero.pos q)
    rw [radiusRatio,Real.lt_sqrt (by norm_num)]
    linarith
  have hn : 0 < min ε (min ((radiusRatio p q-1)/2) ((3-radiusRatio p q)/2)) :=
    lt_min hε (lt_min (by linarith) (by linarith))
  obtain ⟨a,b,ha,_,hx,hu⟩ := route_near p q hn
  obtain ⟨he,hx⟩ := lt_min_iff.mp hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  rw [abs_lt] at h₁ h₂
  refine ⟨a,b,ha,?_,?_,max_lt ?_ ?_,he,hu⟩ <;> linarith

end Poly.Signed
