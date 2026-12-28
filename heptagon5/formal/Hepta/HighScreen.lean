module
public import Hepta.CornerBan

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

open Q42 Filter Set

def screen (d : Circle) : Set ℂ := {z | z∈M.L.P ∧ conj (d*z) ∈ M.L.P}

theorem screen_closed (d : Circle) : IsClosed (M.screen d) :=
  M.L.shape.closed.inter (M.L.shape.closed.preimage (show Continuous (fun z : ℂ => conj (d*z))
    by fun_prop))

theorem screen_flip {d : Circle} {z : ℂ} (hz : z ∈ M.screen d) :
    conj (d*z) ∈ M.screen d := by
  refine ⟨hz.2,?_⟩
  rw [map_mul,conj_conj,← inv_eq_conj (Circle.norm_coe _),inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]
  exact hz.1

def directU (d : Circle) (i : Fin 5) : Circle :=
  (M.g i).u * if (M.g i).rev then d else 1

def changeSide (d : Circle) (i : Fin 5) (z : ℂ) :=
  if (M.g i).rev then conj (d*z) else z

theorem change_mem {d : Circle} {z : ℂ} (hz : z∈M.screen d) (i : Fin 5) :
    M.changeSide d i z ∈ M.screen d := by
  rw [changeSide]
  split
  · exact M.screen_flip hz
  exact hz

theorem change_direct (d i z) :
    (M.g i).t + (M.directU d i:ℂ)*z = M.L.f i (M.changeSide d i z) := by
  rw [← M.fit,Placement.atPt,changeSide,directU,Circle.coe_mul]
  cases (M.g i).rev <;> simp [mul_assoc]

theorem change_twice (d i z) : M.changeSide d i (M.changeSide d i z) = z := by
  simp only [changeSide]
  split
  · rw [map_mul,conj_conj,← inv_eq_conj (Circle.norm_coe _),inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]
  rfl

theorem change_fit (d i) (z) (hz : z∈M.screen d) :
    (M.g i).t + (M.directU d i:ℂ)*z ∈ Hepta.frame 7 1 := by
  rw [M.change_direct]
  exact M.along _ (M.change_mem hz i).1

theorem q_pos : M.q w g 1 false = 1 ↔ w.piece g := by
  have h : sample g 1 false=g := by ext z : 1; simp [sample_apply]
  simp [q,present,h]

theorem q_neg (d : Circle) :
    M.q w g d true = 1 ↔ ∀ᶠ z in (w.U : Filter ℂ), conj (d*g z)∈M.L.P := by
  simp [q,present,Germ.piece,sample_apply]

theorem cover_label (d : Circle) (i) (ha : M.q w (M.L.f i).symm 1 false=1)
    (hb : M.q w (M.L.f i).symm d true=1) :
    ∀ᶠ q in (w.U : Filter ℂ), ∃ z∈M.screen d, (M.g i).t+(M.directU d i:ℂ)*z=q := by
  have h : ∀ᶠ q in (w.U : Filter ℂ), (M.L.f i).symm q∈M.screen d :=
    ((M.q_pos _ _).mp ha).and ((M.q_neg _ _ _).mp hb)
  filter_upwards [h] with q hq
  exact ⟨_,M.change_mem hq i,by rw [M.change_direct,M.change_twice,IsometryEquiv.apply_symm_apply]⟩

end Hepta.Mirror.Hub

