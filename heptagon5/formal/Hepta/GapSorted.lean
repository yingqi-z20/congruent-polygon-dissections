module
public import Hepta.GapOrbit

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

def mirror_gap (d : Bool) (s : ℝ) := if d then 2-s else s

theorem back_turn {t : ℝ} : tick (1-t)=(tick t)⁻¹ := by rw [tick_sub,tick_one,one_div]

theorem gap_control {d : Bool} {s : ℝ} (he : vacant (M.locations w g) s)
    {v : Params} (hv : v.s=mirror_gap d s) (ha : tick v.x=handed d M.a)
    (hb : tick v.y=handed d M.b) (u : Site) (hu : M.occ w g (M.bearing u)=1)
    (t : ℝ) (ht : 0<t) (ht' : t<1) (h : tick t=tick (coord v u)) :
    v.s≤7*t ∧ 7*t≤v.s+5 := by
  rw [M.pos_angle ha hb] at h
  have hm : M.locations w g (M.bearing u) := ⟨M.bearing_mem u,hu⟩
  rw [hv]
  cases d
  · exact he t ht ht' (by rw [h];exact hm)
  have ht'' := he (1-t) (by linarith) (by linarith) (by rw [back_turn,h];simpa [handed] using hm)
  simp only [mirror_gap,ite_true]
  constructor <;> linarith

theorem sorted_out (hr : M.rev=false) (hn : ¬M.AP) (d : Bool)
    {x y : ℝ} (hx : 0<x) (hy : 2*x<y) (hz : 2*y<1+x)
    (ha : tick x=handed d M.a) (hb : tick y=handed d M.b) : False := by
  obtain ⟨p,w,s,hs,hs',ho,he⟩ := M.seed
  let D := M.orbit w M.atRoot hr ho
  let v : Params := ⟨x,y,mirror_gap d s⟩
  have hv : ordered v := by
    refine ⟨hx,hy,hz,?_⟩
    cases d <;> simp [v,mirror_gap] <;> constructor <;> linarith
  apply Board.blocked
  refine ⟨⟨v,(fun p => D.occ p=1),(fun u => D.q u=1),initial hv,
    M.normal (v:=v) hr hn ha hb,D.root,D.follows,D.separate,D.split,?_⟩⟩
  intro u hu k
  exact bands hv u k (M.gap_control w M.atRoot (d:=d) he (v:=v) rfl ha hb u hu)

theorem no_middle_peak (hr : M.rev=false) (hn : ¬M.AP)
    {x y z : ℝ} (hx : 0<x) (hz : 0<z) (hs : x+y+z=1)
    (ha : tick x=M.a) (hb : tick (x+y)=M.b) :
    ¬(x<y ∧ y<z) ∧ ¬(z<y ∧ y<x) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact M.sorted_out hr hn false hx (y:=x+y) (by linarith) (by linarith) ha hb
  rintro ⟨h₁,h₂⟩
  apply M.swap.sorted_out hr (M.swap_not_ap hn) true hz (y:=z+y) (by linarith) (by linarith)
  · rw [show z=1-(x+y) by linarith,back_turn,hb]
    rfl
  rw [show z+y=1-x by linarith,back_turn,ha]
  rfl

end Hepta.Mirror.Hub

