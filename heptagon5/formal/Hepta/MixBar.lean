module
public import Hepta.MixChoice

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


def post (j : ℕ) (b : Bool) :=
  if b then conj ((M.b:ℂ)*(V j-M.c)) else ((M.a⁻¹:Circle):ℂ)*(V j-M.c)

theorem installed (hf : M.Full (V j)) (b : Bool) : M.post j b∈M.L.P := by
  obtain ⟨w⟩ := Germ.exists_germ M.L (vertex_frame j)
  obtain ⟨hl,hr⟩ := hf w
  cases b
  · simpa only [post,Bool.false_eq_true,ite_false,swapConj_false,M.atRoot_apply] using
      M.carries w M.atRoot M.a⁻¹ false (by omega)
  simpa only [post,ite_true,swapConj_true,M.atRoot_apply] using
    M.carries w M.atRoot M.b true (by omega)

def chordL (m : ℕ) (δ : ℝ) := ray (δ-(m:ℝ)/7)
def chordR (m : ℕ) (δ : ℝ) := ray (δ+(m:ℝ)/7)

theorem ends {m : ℕ} {δ : ℝ} (hr : M.rev=true) (h : M.Chord m δ) :
    ∃ i j, M.Endpoint (chordL m δ) i ∧ M.Endpoint (chordR m δ) j := by
  have h₁ := h.row 0 (by omega)
  have h₂ := h.row m le_rfl
  rw [show δ+(2*↑(0:ℕ)-m)/7=δ-(m:ℝ)/7 by push_cast;ring] at h₁
  rw [show δ+(2*m-(m:ℝ))/7=δ+(m:ℝ)/7 by ring] at h₂
  obtain ⟨i,hi⟩ := M.endpoint hr h₁
  obtain ⟨j,hj⟩ := M.endpoint hr h₂
  exact ⟨i,j,hi,hj⟩

structure Bar where
  m : ℕ
  δ : ℝ
  d : ℝ
  r : ℝ
  q : ℝ
  special : Bool
  lo : ℕ
  hi : ℕ
  pose : M.Pose m δ d r q
  left : M.Endpoint (chordL m δ) lo
  right : M.Endpoint (chordR m δ) hi
  pins : ∀ j : ℕ, m<j → j≤3 → ∀ b, M.post j b∈M.L.P
  negative : M.c<0
  usual : special=false → 2/21≤d ∧ d≤1/4 ∧ |r|<d ∧ d+|q|≤m/7 ∧ 13/100< -M.c ∧
    (∀ v : ℝ, (d-|r|)/2≤v → v<2/7 →
       Real.sin ((1/7-v)*pi)≤-M.c*Real.sin ((2/7-v)*pi)) ∧
    (lo=3 → hi=3 → 1/7≤|q|)
  half : special=true → m=2 ∧ r=1/2 ∧ 2*(5/56)-1/2≤d ∧ d≤2*(3/28)-1/2 ∧
    1/5< -M.c ∧ ∀ b, -(M.post 3 b)∈M.L.P

end Hepta.Mirror.Hub

