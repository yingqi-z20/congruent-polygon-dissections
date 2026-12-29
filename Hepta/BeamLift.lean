module
public import Hepta.MomentPencil

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

/-- On a triangle frequency the two rows of the angular block coincide. -/
theorem identical (ha : F.D.agrees j) (v) : sliceDiff (F.D.term j 0 0 v) = 0 := by
  rw [F.D.as_panel F.axis,← Diagram.base,F.D.plain_panel,
    sliceDiff_apply,Panel.act_false,Panel.act_true,ha,starRingEnd_self_apply,sub_self]

def packet (s k : ℕ) (u w : ℕ → Duo) : State :=
  (twist (F.point k) (u (s+k)),twist (F.point k) (w (s-1+k)),twist (F.point k) (w (s+1+k)))

theorem zero_term (j p q) : F.D.term j p q 0 = 0 := by
  rw [F.D.as_panel F.axis,map_zero]

theorem beam_law (hs : 2 ≤ s) (hk : F.h ∣ k) (ha : F.D.agrees (s+k))
    (hv : F.D.Strand u w y) (hl : u (s-2+k)=0) (hr : u (s+2+k)=0) :
    F.Law s (conj (F.point k)) (F.packet s k u w) := by
  have e₀ : s-2+k+1=s-1+k := by omega
  have e₁ : s-2+k+2=s+k := by omega
  have e₂ : s-2+k+3=s+1+k := by omega
  have e₃ : s-2+k+4=s+2+k := by omega
  constructor
  · have h := hv.zero (s+k)
    rw [F.beam_term hk] at h
    exact congrFun h false
  · have h := hv.two (s-2+k)
    rw [e₁,e₀,e₂,e₃,hl,hr,F.zero_term,F.zero_term,smul_zero,zero_add,add_zero] at h
    have e := congrArg sliceDiff h
    rw [map_add,map_add,F.identical ha,zero_add,map_zero,← map_add] at e
    rw [F.beam_term hk,F.beam_term hk,F.beam_term hk] at e
    exact e
  · have h := hv.one (s-2+k)
    rw [e₀,e₁,hl,F.zero_term,zero_add,F.beam_term hk,F.beam_term hk] at h
    exact h
  have h := hv.one (s+k)
  rw [show s+k+1=s+1+k by omega,show s+k+2=s+2+k by omega,hr,F.zero_term,add_zero,
    F.beam_term hk,F.beam_term hk] at h
  exact h

theorem packet_ne (h : u (s+k) false ≠ 0) (w) : F.packet s k u w ≠ 0 := by
  intro e
  have he := congrArg (fun x : State => x.1 false) e
  exact mul_ne_zero (F.point_ne _) h he

end Hepta.Mirror.Frame

