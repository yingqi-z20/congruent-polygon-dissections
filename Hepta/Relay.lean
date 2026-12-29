module
public import Hepta.Panel

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Finset

/-- Matrix of the two residual constraints on two amplitudes, without
a conjugation symmetry assumption between the two frequencies. -/
structure Residual where
  aa : ℂ
  ab : ℂ
  ba : ℂ
  bb : ℂ

namespace Residual
variable (M : Residual)

def vanishes := M.aa = 0 ∧ M.ab = 0 ∧ M.ba = 0 ∧ M.bb = 0
def det := M.aa * M.bb - M.ab * M.ba
def holds (x y : ℂ) := x*M.aa + y*M.ab = 0 ∧ x*M.ba + y*M.bb = 0

theorem full (h : ∀ x y, M.holds x y) : M.vanishes := by
  have h₁ := h 1 0
  have h₂ := h 0 1
  simp [holds] at h₁ h₂
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

theorem reduced {x y} (hn : x ≠ 0 ∨ y ≠ 0) (h : M.holds x y) : M.det = 0 := by
  obtain ⟨h₁,h₂⟩ := h
  unfold det
  rcases hn with h|h
  · apply (mul_eq_zero.mp (show x * _ = 0 from ?_)).resolve_left h
    linear_combination M.bb*h₁ - M.ab*h₂
  · apply (mul_eq_zero.mp (show y * _ = 0 from ?_)).resolve_left h
    linear_combination M.aa*h₂ - M.ba*h₁
end Residual
end Hepta.Jet

namespace Hepta.Diagram
open Jet
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)

def hop (j : ℕ) (a b : Duo) : Duo :=
  -(D.base (j+1)).inv ((D.panel j 1 0).act a + (D.panel (j+2) 0 1).act b)

def skip (j : ℕ) (a b c : Duo) : ℂ :=
  (D.base (j+2)).left (
    ((D.panel (j+1) 1 0).act (D.hop j a b) +
    (D.panel (j+3) 0 1).act (D.hop (j+2) b c)) +
    ((2:ℂ)⁻¹ • (D.panel j 2 0).act a + (D.panel (j+2) 1 1).act b +
     (2:ℂ)⁻¹ • (D.panel (j+4) 0 2).act c))

theorem skip_add (j a b c u v w) :
    D.skip j (a+u) (b+v) (c+w) = D.skip j a b c + D.skip j u v w := by
  simp only [skip,hop,map_add,neg_add,map_neg,smul_add]
  abel

theorem skip_smul (j) (x : ℂ) (a b c) :
    D.skip j (x • a) (x • b) (x • c) = x * D.skip j a b c := by
  have h (y : Duo) : (2:ℂ)⁻¹ • x • y = x • (2:ℂ)⁻¹ • y := smul_comm _ _ _
  simp only [skip,hop,map_smul,← smul_add,← smul_neg,h,smul_eq_mul]

def relay (j : ℕ) : Residual :=
  ⟨D.skip j 0 (D.base (j+2)).R 0,D.skip j 0 0 (D.base (j+4)).R,
    D.skip (j+2) (D.base (j+2)).R 0 0,D.skip (j+2) 0 (D.base (j+4)).R 0⟩

def amplitude (j : ℕ) (u : ℕ → Duo) : ℂ := u j false / (D.base j).b

variable {D} {u w y : ℕ → Duo}

namespace Strand
variable (hs : D.Strand u w y)
include hs

theorem base_act (ha : D.axis = 1) (j) : (D.base j).act (u j) = 0 := by
  rw [base,← D.as_panel ha,hs.zero]

theorem resolved (ha : D.axis = 1) {j} (hb : (D.base j).b ≠ 0) :
    u j = D.amplitude j u • (D.base j).R := (D.base j).resolve hb (hs.base_act ha j)

theorem absent (ha : D.axis = 1) {j} (hd : (D.base j).det ≠ 0) :
    u j = 0 := (D.base j).eq_zero hd (hs.base_act ha j)

theorem first (ha : D.axis = 1) {j} (hd : (D.base (j+1)).det ≠ 0) :
    w (j+1) = D.hop j (u j) (u (j+2)) := by
  apply (D.base _).recover hd
  simpa only [D.as_panel ha,base] using hs.one j

theorem second (ha : D.axis = 1) {j} (hl : (D.base (j+1)).det ≠ 0)
    (hd : (D.base (j+2)).det = 0) (hr : (D.base (j+3)).det ≠ 0) :
    D.skip j (u j) (u (j+2)) (u (j+4)) = 0 := by
  have h := hs.two j
  rw [hs.first ha hl,hs.first ha (j:=j+2) hr,add_assoc] at h
  simp only [D.as_panel ha] at h
  have e := congrArg (D.base (j+2)).left h
  rw [map_add,show (D.panel (j+2) 0 0) = D.base (j+2) by rfl,
    Panel.cancel _ hd,zero_add,map_zero] at e
  exact e

theorem pair (ha : D.axis = 1) {j}
    (h₀ : (D.base j).det ≠ 0) (h₁ : (D.base (j+1)).det ≠ 0)
    (h₂ : (D.base (j+2)).det = 0) (h₃ : (D.base (j+3)).det ≠ 0)
    (h₄ : (D.base (j+4)).det = 0) (h₅ : (D.base (j+5)).det ≠ 0)
    (h₆ : (D.base (j+6)).det ≠ 0)
    (h₂' : (D.base (j+2)).b ≠ 0) (h₄' : (D.base (j+4)).b ≠ 0) :
    (D.relay j).holds (D.amplitude (j+2) u) (D.amplitude (j+4) u) := by
  have h := hs.second ha h₁ h₂ h₃
  have k := hs.second ha (j:=j+2) h₃ h₄ h₅
  rw [hs.absent ha h₀,hs.resolved ha h₂',hs.resolved ha h₄'] at h
  rw [hs.absent ha h₆,hs.resolved ha h₂',hs.resolved ha h₄'] at k
  constructor
  · simp only [relay,← D.skip_smul,← D.skip_add,smul_zero,add_zero,zero_add]
    exact h
  · simp only [relay,← D.skip_smul,← D.skip_add,smul_zero,add_zero,zero_add]
    exact k

end Strand
end Hepta.Diagram

