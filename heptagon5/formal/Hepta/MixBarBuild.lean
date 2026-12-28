module
public import Hepta.MixBar

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


variable {M} {m : ℕ} {δ : ℝ}

theorem Steps.make_bar (a : M.Steps x y) (hc : M.c<0) (hz : 13/100< -M.c)
    (hs : x+y≤1/4) (h : M.Chord m δ) : Nonempty M.Bar := by
  have hd : x+y<2/7 := by linarith
  have hf : ∀ j : ℕ, m<j → j≤3 → M.Full (V j) := by
    intro j hj hu
    have h₀ := h.size
    have hx : j=3 ∨ (j=2 ∧ m=1) := by omega
    rcases hx with rfl|⟨rfl,rfl⟩
    · rw [v3]
      exact a.full_tip hc hd
    exact a.full_two hc hd (h.absent rfl)
  obtain ⟨q,hq⟩ := M.position (d:=x+y) (p:=x-y) a.flip h
    (by rw [← a.ha,ray_tick];congr 1;ring) (by rw [← a.hb,ray_tick];congr 1;ring)
  obtain ⟨i,j,h₁,h₂⟩ := M.ends a.flip h
  refine ⟨⟨m,δ,x+y,x-y,q,false,i,j,hq,h₁,h₂,
    fun k hk hu => M.installed (hf k hk hu),hc,fun _ => ?_,by simp⟩⟩
  have hx := a.xp
  have hy := a.yp
  refine ⟨M.not_short a,hs,abs_lt.mpr ⟨by linarith,by linarith⟩,hq.fence hd hf,hz,?_,?_⟩
  · intro t ht hu
    apply sine_shift (lt_min hx hy) _ hu (a.back hc hd)
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at ht
      rw [min_eq_left h];linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht
    rw [min_eq_right h];linarith
  rintro rfl rfl
  exact hq.doubled (M.third_endpoint h₁) (M.third_endpoint h₂)

theorem Normal.half_bar (a : M.Normal x y) (hc : M.c<0)
    (he : x+y=1/2) (hl : 5/56≤x) (hu : x≤3/28)
    (h : M.Chord 2 δ) : Nonempty M.Bar := by
  obtain ⟨q,hq⟩ := M.position (d:=x-y) (p:=x+y) a.mix h
    (by rw [← a.ha,ray_tick];congr 1;ring) (by rw [← a.hb,ray_tick];congr 1;ring)
  obtain ⟨i,j,h₁,h₂⟩ := M.ends a.mix h
  have hp := a.half_pull hc he hl hu
  dsimp only at hp
  obtain ⟨hp,hm,hf,hg,hz⟩ := hp
  refine ⟨⟨2,δ,x-y,x+y,q,true,i,j,hq,h₁,h₂,?_,hc,by simp,
    fun _ => ⟨rfl,he,by linarith,by linarith,hz,?_⟩⟩⟩
  · intro k hk ht b
    have h' : k=3 := by omega
    subst k
    cases b <;> simp only [post,Bool.false_eq_true,ite_false,ite_true,v3,a.half_sign he,neg_mul,map_neg]
    · exact hp
    exact hg
  intro b
  cases b <;> simp only [post,Bool.false_eq_true,ite_false,ite_true,v3,a.half_sign he,neg_mul,map_neg,neg_neg]
  · exact hm
  exact hf

theorem Normal.negative_bar (a : M.Normal x y) (hc : M.c<0) : Nonempty M.Bar := by
  rcases a.remaining_negative hc with ⟨_,_,hs,hz,h₁⟩|⟨he,hl,hu,_,h₁,h₂⟩
  · have ha : M.pair (V 1) := Classical.byContradiction fun h => h₁ (M.packed (vertex_frame 1) h)
    obtain ⟨m,δ,h⟩ := M.chord hc ha
    exact a.steps.make_bar hc hz hs h
  have ha : M.pair (V 1) := Classical.byContradiction fun h => h₁ (M.packed (vertex_frame 1) h)
  have hb : M.pair (V 2) := Classical.byContradiction fun h => h₂ (M.packed (vertex_frame 2) h)
  obtain ⟨δ,h⟩ := M.chord2 hc ha hb
  exact a.half_bar hc he hl hu h

end Hepta.Mirror.Hub

