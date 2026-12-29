module
public import Hepta.SevenPairs

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Finset
open scoped ComplexConjugate

def duo (a b : ℂ) : Duo := fun x => if x then b else a
@[simp] theorem duo_false (a b) : duo a b false = a := rfl
@[simp] theorem duo_true (a b) : duo a b true = b := rfl

/-- A block in a two-orientation Fourier equation. The second row is
obtained by conjugating and reversing the first one. -/
structure Panel where
  a : ℂ
  b : ℂ

namespace Panel
variable (M : Panel)

def act : Duo →ₗ[ℂ] Duo where
  toFun u := duo (M.a * u false + M.b * u true) (conj M.b * u false + conj M.a * u true)
  map_add' u v := by funext b; cases b <;> simp <;> ring
  map_smul' c u := by funext b; cases b <;> simp <;> ring

theorem act_false (u) : M.act u false = M.a * u false + M.b * u true := rfl
theorem act_true (u) : M.act u true = conj M.b * u false + conj M.a * u true := rfl

def det : ℂ := M.a * conj M.a - M.b * conj M.b

def adj : Panel := ⟨conj M.a, -M.b⟩
def inv : Duo →ₗ[ℂ] Duo := M.det⁻¹ • M.adj.act
def R : Duo := duo M.b (-M.a)
def left : Duo →ₗ[ℂ] ℂ := (LinearMap.proj false).comp M.adj.act
theorem left_apply (u) : M.left u = conj M.a * u false - M.b * u true := by
  change M.adj.act u false = _
  rw [act_false,adj]
  ring

theorem adj_act (u) : M.adj.act (M.act u) = M.det • u := by
  funext b
  cases b <;> simp [act_false,act_true,adj,det] <;> ring

theorem inv_act (h : M.det ≠ 0) (u) : M.inv (M.act u) = u := by
  simp [inv,adj_act,inv_smul_smul₀ h]

theorem recover (hd : M.det ≠ 0) {u y} (h : M.act u + y = 0) : u = -M.inv y := by
  have he := congrArg M.inv h
  rw [map_add,inv_act _ hd,map_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem eq_zero (hd : M.det ≠ 0) {u} (h : M.act u = 0) : u = 0 := by
  simpa [inv_act _ hd] using congrArg M.inv h

theorem cancel (hd : M.det = 0) (u) : M.left (M.act u) = 0 := by
  change M.adj.act (M.act u) false = _
  rw [adj_act,hd,zero_smul,Pi.zero_apply]

theorem resolve (hb : M.b ≠ 0) {u} (h : M.act u = 0) : u = (u false / M.b) • M.R := by
  have he := congrFun h false
  rw [act_false,Pi.zero_apply] at he
  funext b
  cases b
  · simp [R,div_mul_cancel₀ _ hb]
  simp [R]
  field_simp
  linear_combination he

end Panel
end Hepta.Jet

namespace Hepta.Diagram
open Jet Finset
open scoped ComplexConjugate
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)

def panelSum (j p q : ℕ) (b : Bool) :=
  ∑ i, if (g i).rev = b then
    (xy (D.coeff i))^j * D.trans false i ^ p * conj (D.trans false i)^q else 0

def panel (j p q : ℕ) : Panel := ⟨D.panelSum j p q false,D.panelSum j p q true⟩
def base (j : ℕ) : Panel := D.panel j 0 0

theorem trans_pair (i) : D.trans true i = conj (D.trans false i) * (D.axis:ℂ) := by
  simp [trans,Placement.vec,vect,row,mul_comm]

theorem as_panel (ha : D.axis = 1) (j p q u) : D.term j p q u = (D.panel j p q).act u := by
  funext b
  cases b
  · rw [Panel.act_false,panel]
    simp only [term,panelSum,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases (g i).rev <;> simp [freq]
  · rw [Panel.act_true,panel]
    simp only [term,panelSum,map_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hinv (v : Cycle m) : xy v⁻¹ = (xy v)⁻¹ := rfl
    cases (g i).rev <;> simp [freq,trans_pair,ha,xy_conj,hinv]

end Hepta.Diagram

