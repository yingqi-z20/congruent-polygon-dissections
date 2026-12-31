module

public import Rounding.PrepareBasic
public import Rounding.Cutoff
public import Rounding.Packet
public import Rounding.Feasible

@[expose] public section

/-! Integer feasibility and real repair of the tapered window flow.
Tightening the selected intervals adds no violation because there the
tapered value is exactly the prescribed interior value. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
variable {V E : Type} {d : ℕ} (G : Graph V E)

private theorem tighten_error {s a : Finset E} {f g y : E → ℝ} {ε b : ℝ}
    (hε : 0 < ε) (hb : 0 ≤ b) (hg : ∀ e ∈ s, ε ≤ g e ∧ g e ≤ 1-ε)
    (hy : ∀ e ∈ a, y e = g e)
    (herr : ∀ e ∈ s, max (min 0 (f e) - y e) 0 + max (y e - max 1 (f e)) 0 ≤ b) :
    (∑ e ∈ s, (max (lower a f e - y e) 0 + max (y e - upper a f e) 0)) ≤ (s.card : ℝ)*b := by
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro e he
  by_cases ha : e ∈ a
  · obtain ⟨hl,hu⟩ := hg e he
    rw [lower,upper,ite_eq_left ha,ite_eq_left ha,hy e ha,
      max_eq_right (by linarith : 0-g e ≤ 0),max_eq_right (by linarith : g e-1 ≤ 0),zero_add]
    exact hb
  rw [lower,upper,ite_eq_right ha,ite_eq_right ha]
  exact herr e he

theorem prepare (π : V → Grid d) (S s a : Finset E) (f g z : E → ℝ)
    {R P H t B : ℕ} {M ε η : ℝ} (hH : 1 ≤ H) (hM : 0 ≤ M) (hε : 0 < ε)
    (hscale : M ≤ ε * H)
    (has : a ⊆ s) (hs : s ⊆ S)
    (ha : ∀ e ∈ a, π (G.src e) ∈ box 0 P)
    (hwin : ∀ e ∈ S, π (G.src e) ∈ box 0 (P+(R+1)*(H*t+4)) → e ∈ s)
    (hp : G.Packed S π R M z)
    (hz : ∀ e ∈ s, z e = f e - g e)
    (hg : ∀ e ∈ s, ε ≤ g e ∧ g e ≤ 1-ε)
    (hf : IsIntOn s f) (hB : 1 ≤ B) (hfb : ∀ e ∈ s, |f e| ≤ (B:ℝ))
    (herr : (s.card : ℝ) * (M/(2:ℝ)^t) ≤ η) (hη : η < 1) (hsmall : η ≤ ε/2) :
    ∃ y g₀, G.Prepared s a π f g y g₀ R B M ε η := by
  obtain ⟨y,hpack,hy,hyerr,hyout⟩ :=
    G.cutoff π S s a f g z hH hM hε hscale has hs ha hwin hp hz hg
  have he := (tighten_error hε (by positivity) hg hy hyerr).trans herr
  have hl := lower_int a hf
  have hh := upper_int a hf
  obtain ⟨hex,g₀,hbal,hbox,hclose,hout⟩ := G.feasible s f (lower a f) (upper a f) y
    hf hl hh (fun e _ => lower_upper a f e) hpack.bal he hη
  have hgb (e) (he : e ∈ s) : |g₀ e| ≤ (B:ℝ) := interval_abs hB (hfb e he) (hbox e he)
  refine ⟨y,g₀,has,hε,hl,hh,hex,hpack,hy,hbal,hbox,hclose,?_,?_,hB,hfb,hgb,?_⟩
  · intro e he
    have hc := hclose e (has he)
    rw [hy e he,abs_le] at hc
    obtain ⟨hl',hh'⟩ := hg e (has he)
    constructor <;> linarith
  · intro e he
    exact ⟨hyout e he,(hout e he).trans (hyout e he)⟩
  · exact fun e he => pair_abs (hgb e he) (hfb e he)

end Rounding.Graph
