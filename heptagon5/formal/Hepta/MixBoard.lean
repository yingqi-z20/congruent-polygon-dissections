module
public import Hepta.MixLamps
public import Hepta.MixShort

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


structure Normal (x y : ℝ) : Prop where
  mix : M.rev=true
  np : ¬M.AP
  xp : 0<x
  xy : x<y
  bounded : x+y<1
  ha : tick x=M.a
  hb : tick y=M.b

def E (F B : ℕ) :=
  ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), M.occ w g 1=1 ∧
    ∀ t : ℝ, -(B:ℝ)/224<t → t<F/224 → (tick t)^M.h=1 → M.occ w g (tick t)=1 → t=0

def mixedOrbit (hr : M.rev=true) (ho : M.occ w g 1=1) : Play.Lamps where
  occ u := M.occ w g (M.bearing u)
  q u := M.q w g (M.bearing u.pt) u.b
  root := by simpa [bearing,Gap.origin] using ho
  cap _ := M.occ_bound _ _ _
  law u b := by
    change M.occ w g (M.bearing u) = M.q w g (M.bearing (u.go (!b) 0)) b +
      M.q w g (M.bearing (u.go (!b) 1)) b + M.q w g (M.bearing u) (!b)
    rw [bearing_l,bearing_r]
    cases b
    · simp [occ,hr,div_eq_mul_inv]
    rw [M.balance]
    simp [hr]

variable {M} (a : M.Normal x y)

namespace Normal
include a

theorem angle (u : Site) : tick (coord ⟨x,y,0⟩ u)=M.bearing u :=
  M.pos_angle (d:=false) (v:=⟨x,y,0⟩) a.ha a.hb u

theorem avoid (D : Play.Scene) (hd : ∀ p∈D.extra,M.bearing p≠1)
    (v : Site) (hv : Play.forbidden D v) (k : ℤ) : coord ⟨x,y,0⟩ v≠k := by
  intro hh
  have he : M.bearing v=1 := by rw [← a.angle,hh,tick_iff.mpr ⟨k,rfl⟩]
  rcases v with ⟨i,j⟩
  dsimp [Play.forbidden] at hv
  rcases hv with h|⟨rfl,h⟩|⟨rfl,h⟩|h
  · have hu : ¬M.F.unified := fun hf => by have := M.uniform.mp hf;rw [a.mix] at this;contradiction
    apply h
    simpa [Frame.d,hu] using M.phase_dvd (i:=i) (j:=j) he
  · dsimp [bearing] at he
    rw [zpow_neg,mul_comm,← div_eq_mul_inv,← div_zpow] at he
    rw [Int.natAbs_neg] at h
    have hw := zabs he
    rw [h,div_pow,div_eq_one] at hw
    exact M.no_third (by rw [div_pow,hw,div_self'])
  · dsimp [bearing] at he
    rw [← mul_zpow] at he
    have hx := zabs he
    rw [h,pow_one] at hx
    exact a.np (.inl hx)
  exact hd _ h he

theorem view (r : Play.Request) (h : M.E r.F r.B) :
    ∃ L : Play.Lamps, ∀ (u : Site), L.occ u=1 → ∀ k : ℤ,
      (Play.lower r u k).ok ⟨x,y,0⟩ ∨ (Play.upper r u k).ok ⟨x,y,0⟩ ∨
      (r.B≠0 ∧ r.F≠0 ∧ coord ⟨x,y,0⟩ u=k) := by
  obtain ⟨p,w,g,ho,hq⟩ := h
  refine ⟨M.mixedOrbit w g a.mix ho,fun u hu k => Play.bands u k r ?_⟩
  intro t ht hs he
  rw [a.angle] at he
  exact hq t ht hs (he.symm ▸ M.bearing_mem u) (by rw [he];exact hu)

theorem blocked {D : Play.Scene} (hc : Play.Closed D)
    (hd : ∀ p∈D.extra,M.bearing p≠1)
    (hs : Satisfies ⟨x,y,0⟩ D.rows) (h : M.E D.fst.F D.fst.B) (g : M.E D.snd.F D.snd.B) : False := by
  have hf : ∀ n, M.E (D.win n).F (D.win n).B := by intro n;cases n;exact h;exact g
  choose L hL using fun n => a.view (D.win n) (hf n)
  apply Play.Board.blocked hc
  refine ⟨⟨⟨x,y,0⟩,fun n p => (L n).occ p=1,fun n u => (L n).q u=1,?_,
    a.avoid D hd,fun n => (L n).root,fun n => (L n).follows,
    fun n => (L n).separate,fun n => (L n).split,hL⟩⟩
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · exact Play.initial (v:=⟨x,y,0⟩) ⟨a.xp,a.xy,a.bounded⟩ r hr
  exact hs _ hr

end Normal
end Hepta.Mirror.Hub

