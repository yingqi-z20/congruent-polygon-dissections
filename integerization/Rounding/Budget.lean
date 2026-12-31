module

public import Rounding.Scale
public import Rounding.PrepareBasic
public import Rounding.MomentTotal
public import Rounding.Measure

/-! Specialize the price and displacement bounds to a batch.
The window count bounds the weighted residual and the contribution of
the real comparison flow. The fringe count pays for the discarded edges. -/

@[expose] public section
noncomputable section
namespace Rounding
open Graph
open scoped Classical

variable {V E : Type} {d B L R H t ℓ : ℕ} {p : Size}
  {M M' ε η a : ℝ} {G : Graph V E} {π : V → Grid d}
  {q : Finset V} {s tight : Finset E} {f g y g₀ F : E → ℝ}

private theorem momentBound_mono (d B R r : ℕ) {v v' o o' : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hv : v ≤ v') (ho : o ≤ o') :
    momentBound d B R r M η v o ≤ momentBound d B R r M η v' o' := by
  let k := (B : ℝ) * d * M * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) / r +
    (B : ℝ) * d * η * vol d r
  let k' := (B : ℝ) * d * (2*B) * vol d r
  have eq (x y : ℝ) : momentBound d B R r M η x y = x * k + y * k' := by
    unfold momentBound k k'
    ring
  rw [eq, eq]
  exact add_le_add (mul_le_mul_of_nonneg_right hv (by unfold k; positivity))
    (mul_le_mul_of_nonneg_right ho (by unfold k'; positivity))

theorem Good.small_moment (h : Good d B L R p M M' ε H t ℓ η a)
    (hp : G.Prepared s tight π f g y g₀ R B M ε η)
    (hc : G.Controlled s tight q f g₀ F B (diameterD d B L t ε))
    (hmin : G.Minimizes s f (lower tight f) (upper tight f)
      (G.measure q π p.r) (tests d (p.extent B L) p.r) F)
    (hspan : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) (p.extent B L))
    (hwin : s.card ≤ windowCount d B L p.w)
    (hout : (s.filter fun e => ¬G.inner q e).card ≤ fringeCount d B L p.w) :
    ∀ (x : Grid d) (j : Fin d),
      |∑ v ∈ box (0 : Grid d) p.r, G.moment s π p.r (F-f) (x+v) j| ≤
        2*a * (vol d p.r : ℝ)^2 := by
  have hv : (s.card : ℝ) ≤ windowCount d B L p.w := by exact_mod_cast hwin
  have ho : ((s.filter fun e => ¬G.inner q e).card : ℝ) ≤ fringeCount d B L p.w := by
    exact_mod_cast hout
  have hr : 0 < p.r := hp.Bpos.trans h.radius
  have herr := (hp.packed.moment_total hspan h.mass h.reach hr hp.close hp.diff q
    (tests d (p.extent B L) p.r)).trans (momentBound_mono d B R p.r h.mass h.positive hv ho)
  have hmass := hc.mass.trans (mul_le_mul_of_nonneg_right hv (by positivity))
  have he := G.measure_energy hp.lo hp.hi hmin hp.bal hp.box hspan hf hc.shift hc.path
    hmass herr (by positivity) h.seg (by exact_mod_cast h.back)
  have he' : Graph.energy s (G.measure q π p.r) (tests d (p.extent B L) p.r) (F-f) ≤
      a^2 * (vol d p.r : ℝ)^3 := he.trans h.energy
  intro x j
  apply (G.measure_moment h.allowance hspan hsrc hc.shift he' x j).trans
  have hfringe := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ho (by positivity : 0 ≤ 2 * (B : ℝ)))
      (Nat.cast_nonneg B : 0 ≤ (B : ℝ))).trans h.fringe
  linarith [mul_le_mul_of_nonneg_left hfringe (Nat.cast_nonneg (vol d p.r) :
    0 ≤ (vol d p.r : ℝ))]

end Rounding
