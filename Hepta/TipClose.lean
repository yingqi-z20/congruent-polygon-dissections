module
public import Hepta.TipSelect

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate
open Gr Petal Gap Mix Q42 Mix.Play
open scoped Classical
open Filter hiding pi
open Real (pi)

variable {M : Hub} {x y t r l : ℝ} {d : Circle} {p : ℂ}

open Sun Tip
namespace Normal
variable (a : M.Normal x y) (hc : 0<M.c)


include a hc
theorem no_narrow (hx : x<1/21) (hy : 4/5<y) (he : x=5*y-4 ∨ y=5/6) : False := by
  obtain ⟨a₂,a₃,b₂,c₂,b₃,c₃⟩ := a.far_positions hc
  have ht : V 2*V 1=V 3 := vertex_step 2 1
  have hr : conj (V 3)*V 1=conj (V 2) := vertex_back 2 1
  have finish (hn : M.Neighbours)
      (h : (M.Sole (V 2) ∧ M.Sole (V 3)) ∨
        (M.Sole (conj (V 3)) ∧ M.Sole (conj (V 2)))) : False := by
    rcases h with ⟨h₂,h₃⟩|⟨h₃,h₂⟩
    · exact a.pair_exclude hc hx hy he hn (vertex_seven 2) h₂ (ht.symm ▸ h₃)
    exact a.pair_exclude hc hx hy he hn (vertex_inv 3) h₃ (hr.symm ▸ h₂)
  by_cases h₁ : M.pair (V 1)
  · have part := M.two_in_row h₁ a₂
    by_cases h₀ : M.cluster (conj (V 1))
    · apply finish (a.pull_first hc hx hy h₀)
      rcases part with ⟨ha,_⟩|⟨ha,_⟩
      · exact .inl ⟨M.sole_at b₂ (across_pair cross_norm ha),M.sole_at b₃ (across_pair far_norm ha)⟩
      exact .inr ⟨M.sole_at c₃ (by rw [conj_conj];exact opposite far_norm ha),
        M.sole_at c₂ (by rw [conj_conj];exact opposite cross_norm ha)⟩
    have hn : ¬M.cluster (V 1) := fun h => h₀ (cluster_flip h)
    rcases part with ⟨ha,hb⟩|⟨ha,hb⟩
    · apply a.triple_exclude hc hx he (vertex_seven 1) (M.sole_at hn (fun h => opposite cross_norm h hb))
      · rw [vertex_step];exact M.sole_at b₂ (across_pair cross_norm ha)
      rw [vertex_step];exact M.sole_at b₃ (across_pair far_norm ha)
    apply a.triple_exclude hc hx he (vertex_inv 3)
      (M.sole_at c₃ (by rw [conj_conj];exact opposite far_norm ha))
    · rw [hr];exact M.sole_at c₂ (by rw [conj_conj];exact opposite cross_norm ha)
    rw [show conj (V 3)*V 2=conj (V 1) from vertex_back 1 2]
    exact M.sole_at h₀ (by rw [conj_conj];exact fun h => across_pair cross_norm h hb)
  have hm : ¬M.pair (conj (V 1)) := by
    rw [M.conjugate_pair,conj_conj,or_comm,←M.conjugate_pair];exact h₁
  have hf : M.Full (conj (V 1)) := fun w => a.near_two hc hx hy w (M.seed_occ w hm)
  apply finish (a.pull_first hc hx hy ((M.pair_or
    ((vertex_inv 1).trans (one_pow _).symm)).resolve_left hm))
  have no₂ (h : V 2∈M.L.part 0) : conj (V 3)∉M.L.part 0 := by
    rw [← vertex_other 4 3 rfl,← show V 2*V 2=V 4 from vertex_step 2 2]
    exact a.spaced_out hx hy he hf (vertex_seven 2) h
  have no₃ (h : V 3∈M.L.part 0) : conj (V 2)∉M.L.part 0 := by
    rw [← vertex_other 5 2 rfl,← show V 3*V 2=V 5 from vertex_step 3 2]
    exact a.spaced_out hx hy he hf (vertex_seven 3) h
  rcases M.conjugate_pair.mp a₂ with h|h
  · have hv := (M.conjugate_pair.mp a₃).resolve_right (no₂ h)
    exact .inl ⟨M.sole_at b₂ (no₃ hv),M.sole_at b₃ (no₂ h)⟩
  have hv := (M.conjugate_pair.mp a₃).resolve_left (fun w => no₃ w h)
  exact .inr ⟨M.sole_at c₃ (by rw [conj_conj];exact fun w => no₃ w h),
    M.sole_at c₂ (by rw [conj_conj];exact fun w => no₂ w hv)⟩

end Normal
end Hepta.Mirror.Hub

