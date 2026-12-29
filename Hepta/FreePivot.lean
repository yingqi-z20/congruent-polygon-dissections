module
public import Hepta.Coupled
public import Hepta.FourthResidual

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate


variable {m : ℕ} {g : Fin 5 → Placement} (D : Diagram g m)

/-- Pivot on the first row at a singular neighbour. -/
def pivotStep (j : ℕ) (a b : Duo) : Duo :=
  -(D.base (j+1)).solve ((D.panel j 1 0).act a + (D.panel (j+2) 0 1).act b)

def residualAt (j : ℕ) (a b c : Duo) : ℂ :=
  (D.base (j+2)).left (
    ((D.panel (j+1) 1 0).act (D.pivotStep j a b) +
    (D.panel (j+3) 0 1).act (D.pivotStep (j+2) b c)) +
    ((2:ℂ)⁻¹ • (D.panel j 2 0).act a + (D.panel (j+2) 1 1).act b +
     (2:ℂ)⁻¹ • (D.panel (j+4) 0 2).act c))

theorem solve_add (P : Panel) (x y) : P.solve (x+y) = P.solve x + P.solve y := by
  unfold Panel.solve
  split
  · funext b
    cases b <;> simp [add_div]
  exact map_add _ _ _

theorem solve_smul (P : Panel) (c : ℂ) (x) : P.solve (c • x) = c • P.solve x := by
  unfold Panel.solve
  split
  · funext b
    cases b <;> simp [mul_div_assoc]
  exact map_smul _ _ _

theorem residual_add (j a b c u v w) :
    D.residualAt j (a+u) (b+v) (c+w) =
      D.residualAt j a b c + D.residualAt j u v w := by
  simp only [residualAt,pivotStep,solve_add,map_add,neg_add,map_neg,smul_add]
  abel

theorem residual_smul (j) (x : ℂ) (a b c) :
    D.residualAt j (x • a) (x • b) (x • c) = x * D.residualAt j a b c := by
  have h (y : Duo) : (2:ℂ)⁻¹ • x • y = x • (2:ℂ)⁻¹ • y := smul_comm _ _ _
  simp only [residualAt,pivotStep,map_smul,← smul_add,solve_smul,← smul_neg,h,smul_eq_mul]

theorem reg_eq {j a b c} (hl : D.Regular (j+1)) (hr : D.Regular (j+3)) :
    D.residualAt j a b c = D.skip j a b c := by
  rw [residualAt,pivotStep,pivotStep,Panel.solve,ite_eq_right hl,Panel.solve,ite_eq_right hr]
  rfl

def upward (j : ℕ) := (D.base (j+1)).left ((D.panel j 1 0).act (D.base j).R)
def downward (j : ℕ) := (D.base j).left ((D.panel (j+1) 0 1).act (D.base (j+1)).R)

def joint (j : ℕ) : Coupled :=
  ⟨D.upward (j+4),D.downward (j+4),(D.relay j).ab,(D.relay j).aa,
    D.residualAt (j+2) (D.base (j+2)).R 0 0,
    D.residualAt (j+2) 0 (D.base (j+4)).R 0,
    D.residualAt (j+3) 0 (D.base (j+5)).R 0⟩

variable {D} {u w y : ℕ → Duo} {j : ℕ}

namespace Strand
variable (hs : D.Strand u w y)
include hs

theorem fixedStep (ha : D.axis = 1) (hl : D.Regular (j+1)) :
    w (j+1) = D.pivotStep j (u j) (u (j+2)) := by
  rw [pivotStep,Panel.solve,ite_eq_right hl]
  exact hs.first ha hl

theorem looseStep (ha : D.axis = 1) (hl : D.Singular (j+1)) :
    ∃ t : ℂ, w (j+1) = t • (D.base (j+1)).R + D.pivotStep j (u j) (u (j+2)) := by
  refine ⟨w (j+1) false / (D.base (j+1)).b,?_⟩
  apply sub_eq_iff_eq_add.mp
  apply Panel.loose _ _ hl.1 hl.2
  simpa only [D.as_panel ha,base] using hs.one j

theorem erase (ha : D.axis=1) (hd : D.Singular (j+2))
    (hl : D.Regular (j+1) ∨ D.Singular (j+1) ∧ D.upward (j+1)=0)
    (hr : D.Regular (j+3) ∨ D.Singular (j+3) ∧ D.downward (j+2)=0) :
    D.residualAt j (u j) (u (j+2)) (u (j+4))=0 := by
  have h₁ : (D.base (j+2)).left ((D.panel (j+1) 1 0).act (w (j+1))) =
      (D.base (j+2)).left ((D.panel (j+1) 1 0).act (D.pivotStep j (u j) (u (j+2)))) := by
    rcases hl with h|⟨h,e⟩
    · rw [hs.fixedStep ha h]
    obtain ⟨t,hv⟩ := hs.looseStep ha h
    rw [hv,map_add,map_add,map_smul,map_smul,show (D.base (j+2)).left
      ((D.panel (j+1) 1 0).act (D.base (j+1)).R)=0 from e,smul_zero,zero_add]
  have h₃ : (D.base (j+2)).left ((D.panel (j+3) 0 1).act (w (j+3))) =
      (D.base (j+2)).left ((D.panel (j+3) 0 1).act (D.pivotStep (j+2) (u (j+2)) (u (j+4)))) := by
    rcases hr with h|⟨h,e⟩
    · rw [hs.fixedStep ha (j:=j+2) h]
    obtain ⟨t,hv⟩ := hs.looseStep ha (j:=j+2) h
    rw [hv,map_add,map_add,map_smul,map_smul,show (D.base (j+2)).left
      ((D.panel (j+3) 0 1).act (D.base (j+3)).R)=0 from e,smul_zero,zero_add]
  have h := hs.two j
  simp only [D.as_panel ha] at h
  have e := congrArg (D.base (j+2)).left h
  rw [map_add,map_add,show (D.panel (j+2) 0 0) = D.base (j+2) by rfl,
    Panel.cancel _ hd.1,zero_add,map_add,h₁,h₃,← map_add,← map_add,map_zero] at e
  exact e

end Strand
end Hepta.Diagram

