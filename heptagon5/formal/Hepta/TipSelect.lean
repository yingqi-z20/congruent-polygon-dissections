module
public import Hepta.TipSlots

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
theorem triple_exclude (hx : x<1/21) (he : x=5*y-4 ∨ y=5/6)
    (ht : p^7=1) (hp : M.Sole p) (hq : M.Sole (p*V 1)) (hr : M.Sole (p*V 2)) : False := by
  obtain ⟨t,hl,hu,hf⟩ := M.crest_pick 0 ht
  refine a.no_three hc (t:=t) hx he (by linarith) (by linarith) ?_
  intro i hi
  refine ⟨by rw [M.crest_step,hf,mul_pow,ht,vertex_seven,one_mul],?_⟩
  interval_cases i
  · simpa [hf] using hp
  · rw [M.crest_step,hf];exact hq
  rw [M.crest_step,hf];exact hr

theorem pair_exclude (hx : x<1/21) (hy : 4/5<y) (he : x=5*y-4 ∨ y=5/6)
    (hn : M.Neighbours) (ht : p^7=1) (hp : M.Sole p) (hq : M.Sole (p*V 1)) : False := by
  obtain ⟨t,hl,hu,hf⟩ := M.crest_pick x ht
  have h₁ : M.Pin t := by rw [← hf] at ht hp;exact ⟨ht,hp⟩
  have h₂ : M.Pin (t+1/7) := by
    have hj : M.crest (t+1/7)=p*V 1 := by simpa only [Nat.cast_one,hf] using M.crest_step t 1
    exact ⟨by rw [hj,mul_pow,ht,vertex_seven,one_mul],by rwa [hj]⟩
  obtain ⟨h₃,h₄⟩ := (a.avoid_pin hn h₁).next hl hu (by linarith) (a.avoid_pin hn h₂)
    (a.third_angle (a.anchor_y hc hx he) h₂ 1)
  refine a.no_two hc hx he h₃ h₄ ?_
  intro i hi
  interval_cases i
  · simpa using h₁
  simpa using h₂

omit hc in
theorem spaced_out (hx : x<1/21) (hy : 4/5<y) (he : x=5*y-4 ∨ y=5/6)
    (hf : M.Full (conj (V 1))) (ht : p^7=1) (hp : p∈M.L.part 0) :
    p*V 2∉M.L.part 0 := by
  intro hq
  obtain ⟨t,hl,hu,hv⟩ := M.crest_pick x ht
  have h₁ : Avoids x y t := a.avoid_full hf (by rw [hv,ht]) (by rwa [hv])
  have h₂ : M.crest (t+2/7)=p*V 2 := by
    rw [show t+(2:ℝ)/7=t+(2:ℕ)/7 by norm_num,M.crest_step,hv]
  refine h₁.not_two hl hu ?_ (by linarith) (a.avoid_full hf
    (by rw [h₂,mul_pow,ht,vertex_seven,one_mul]) (by rwa [h₂]))
  rcases he with he|he <;> linarith [a.xp]

theorem far_positions :
    M.pair (V 2) ∧ M.pair (V 3) ∧
    ¬M.cluster (V 2) ∧ ¬M.cluster (conj (V 2)) ∧
    ¬M.cluster (V 3) ∧ ¬M.cluster (conj (V 3)) := by
  obtain ⟨ha,hb⟩ := a.far_side hc
  have hf {q : ℂ} (hq : q^7=1) (hn : ¬M.cluster q) : M.pair q :=
    (M.pair_or (hq.trans (one_pow _).symm)).resolve_right hn
  have hg {q : ℂ} (hn : ¬M.cluster q) : ¬M.cluster (conj q) := by
    intro hm
    exact hn (by simpa only [conj_conj] using cluster_flip hm)
  exact ⟨hf (vertex_seven 2) ha,hf (vertex_seven 3) hb,ha,hg ha,hb,hg hb⟩

end Normal
end Hepta.Mirror.Hub

