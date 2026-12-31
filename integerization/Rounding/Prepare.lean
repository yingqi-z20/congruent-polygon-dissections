module

public import Rounding.PrepareWindow
public import Rounding.Distance
public import Rounding.EnergyMove

@[expose] public section

/-! For every legal integer solution, its residual against the real
solution has a gap on all tightened edges. This supplies the directed
walks and coefficient bounds used in the energy estimate. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
variable {V E : Type} {d : ℕ} {G : Graph V E}

theorem Legal.tight {s a : Finset E} {f F : E → ℝ}
    (h : G.Legal s f (lower a f) (upper a f) F) (has : a ⊆ s) (e : E) (he : e ∈ a) :
    F e = 0 ∨ F e = 1 := by
  have hb := h.2.2.1 e (has he)
  rw [lower,upper,ite_eq_left he,ite_eq_left he] at hb
  exact integral_bit (h.1 e (has he)) hb.1 hb.2

theorem Legal.keep {s a : Finset E} {f F : E → ℝ}
    (h : G.Legal s f (lower a f) (upper a f) F) (e : E) (he : e ∈ s)
    (hl : 0 ≤ f e) (hh : f e ≤ 1) : F e = 0 ∨ F e = 1 := by
  have hb := h.2.2.1 e he
  simp only [lower,upper,min_eq_left hl,max_eq_left hh,ite_self] at hb
  exact integral_bit (h.1 e he) hb.1 hb.2

theorem Prepared.control {G : Graph V E} {s a : Finset E} {π : V → Grid d}
    {f g y g₀ F : E → ℝ} {R B t : ℕ} {M ε η K : ℝ}
    (h : G.Prepared s a π f g y g₀ R B M ε η)
    (hF : G.Legal s f (lower a f) (upper a f) F)
    (q : Finset V) (hK : 0 ≤ K) (ht : q.card < 2^t)
    (hdeg : ∀ v : V, (s.filter (fun e => G.src e = v ∨ G.dst e = v)).card ≤ B)
    (hc : G.Expansion q a K) :
    G.Controlled s a q f g₀ F B (distanceBound K B (2*(B:ℝ)) (ε/2) t) := by
  have hb (e) (he : e ∈ s) : |F e| ≤ (B:ℝ) :=
    interval_abs h.Bpos (h.fbound e he) (hF.2.2.1 e he)
  have hu (e) (he : e ∈ s) : |(F-g₀) e| ≤ 2*(B:ℝ) := pair_abs (hb e he) (h.gbound e he)
  have hl (e) (he : e ∈ a) : ε/2 ≤ |(F-g₀) e| := by
    obtain ⟨hl',hu'⟩ := h.margin e he
    rw [Pi.sub_apply]
    rcases hF.tight h.subset e he with h₀ | h₁
    · exact hl'.trans (by rw [h₀,zero_sub,abs_neg]; exact le_abs_self _)
    · apply le_trans _ (le_abs_self _)
      rw [h₁]
      linarith
  have hbal : G.Bal s (F-g₀) := by
    simpa only [sub_sub_sub_cancel_right] using sub_balanced hF.2.1 h.bal
  refine ⟨hF.1,hF.tight h.subset,hF.keep,hb,fun e he => pair_abs (hb e he) (h.fbound e he),
    hu,?_,?_⟩
  · rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hu
  · intro u hu' v hv
    obtain ⟨p,hp,hc'⟩ := G.distance q s a (F-g₀) hK (by positivity) (half_pos h.pos) ht
      hdeg h.subset hc hbal hu hl u hu' v hv
    exact ⟨p,hp,Nat.cast_le.mpr hc'⟩

end Rounding.Graph
