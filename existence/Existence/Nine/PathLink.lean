module

public import Existence.Nine.Model
public import Existence.Nine.PathFold

/-! Interpret a concrete list of two-edge moves in a graph with the same
fixed base point throughout. All intermediate coordinates are genuine Γ
offsets, and every move uses two tested legal edges. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Paths
open Rounding

def src (z : ℂ) (s : ZMod 3) (a : Γ) (ha : z + (a:ℂ) ∈ P) : pat.V z :=
  ⟨(.inl s,a),ha⟩

def dst (z : ℂ) (a : Γ) (ha : z + (a:ℂ) ∈ Y) : pat.V z :=
  ⟨(.inr (),a),ha⟩

private theorem voff (i : H) : (pat.v i : ℂ) = gf i vv := rfl

variable {z : ℂ} {s t : ZMod 3} {x y : ℂ} {n : ℕ}

theorem back (b : Γ) (hb : z + (b:ℂ) ∈ Y) (j : H) (hj : z + (b:ℂ) - gf j vv ∈ P) :
    ∃ (a : Γ) (ha : z + (a:ℂ) ∈ P), z + (a:ℂ) = z + (b:ℂ) - gf j vv ∧
    (pat.graph z).Link (dst z b hb) (src z (pat.src j) a ha) 1 := by
  let a := b - pat.v j
  have he : z + (a:ℂ) = z + (b:ℂ) - gf j vv := by
    unfold a
    rw [AddSubgroup.coe_sub, voff, add_sub_assoc]
  have ha : z + (a:ℂ) ∈ P := he.symm ▸ hj
  refine ⟨a,ha,he,?_⟩
  have h : z + (a:ℂ) ∈ pat.legal j := ⟨ha,by rw [he,sub_add_cancel]; exact hb⟩
  have l := edge_bwd pat z j a h
  convert l using 1 <;> try rfl
  apply Subtype.ext
  exact Prod.ext rfl (sub_add_cancel _ _).symm

theorem realize (h : Route s x t y n) (a : Γ) (ha : z + (a:ℂ) ∈ P) (he : z + (a:ℂ) = x) :
    ∃ (b : Γ) (hb : z + (b:ℂ) ∈ P), z + (b:ℂ) = y ∧
      (pat.graph z).Link (src z s a ha) (src z t b hb) (2*n) := by
  induction h generalizing a with
  | refl => exact ⟨a,ha,he,.refl _ _ _⟩
  | @step i j x u y t n hx ht hu hp _ ih =>
    let b := a + pat.v i
    have he' : z + (b:ℂ) = x + gf i vv := by
      unfold b
      rw [AddSubgroup.coe_add,← add_assoc,he,voff]
    have hb : z + (b:ℂ) ∈ Y := he'.symm ▸ ht
    have hr : z + (b:ℂ) - gf j vv = u := by rw [he',hu,add_sub_cancel_right]
    obtain ⟨c,hc,hcu,hl⟩ := back b hb j (hr.symm ▸ hp)
    obtain ⟨d,hd,hdy,hl'⟩ := ih c hc (hcu.trans hr)
    have hlegal : z + (a:ℂ) ∈ pat.legal i := ⟨ha,by rwa [he]⟩
    refine ⟨d,hd,hdy,?_⟩
    rw [Nat.mul_succ,add_comm]
    exact ((edge_fwd pat z i a hlegal).trans hl).trans hl'

theorem fixed_end {a b : Γ} {ha : z + (a:ℂ) ∈ P} {hb : z + (b:ℂ) ∈ P}
    (h : Route s (z + (a:ℂ)) t (z + (b:ℂ)) n) :
    (pat.graph z).Link (src z s a ha) (src z t b hb) (2*n) := by
  obtain ⟨c,hc,he,hl⟩ := realize h a ha rfl
  obtain rfl : c = b := Subtype.ext (add_left_cancel he)
  exact hl

def Disk := ∀ {x : ℂ}, ‖x‖ ≤ 3/20 → x ∈ P

def Small := ∀ (s t : ZMod 3) {x y : ℂ}, ‖x‖ ≤ 3/20 → ‖y‖ ≤ 3/20 →
  (y = x ∨ ∃ j : ℕ, y = x + lam * U^j ∨ y = x - lam * U^j) → ∃ n, Route s x t y n ∧ n ≤ 20

def Descent := ∀ (s : ZMod 3) {x : ℂ}, x ∈ D → x ∈ P → 3/20 < ‖x‖ →
  ∃ t y n, Route s x t y n ∧ n ≤ 2 ∧ ‖y‖^2 + 1/1000 ≤ ‖x‖^2

def Incoming := ∀ y ∈ D, y ∈ Y → ∃ i : H, y - gf i vv ∈ P

def node (hd : Disk) (z : ℂ) (x : Center z) : pat.V z :=
  src z 0 x.val (hd x.property)

theorem jumps (hd : Disk) (hs : Small) (z : ℂ) :
    Jumps (pat.graph z) gen z (node hd z) 40 := by
  intro x y j h
  have h' : z + (y.val:ℂ) = z + (x.val:ℂ) + lam * U^j ∨
      z + (y.val:ℂ) = z + (x.val:ℂ) - lam * U^j := by
    rcases h with h|h
    · have he : (y.val:ℂ) - (x.val:ℂ) = U^j * lam := congrArg (fun v : Γ => (v:ℂ)) h
      left
      rw [sub_eq_iff_eq_add.mp he]
      ring
    · have he : (y.val:ℂ) - (x.val:ℂ) = -(U^j * lam) := congrArg (fun v : Γ => (v:ℂ)) h
      right
      rw [sub_eq_iff_eq_add.mp he]
      ring
  obtain ⟨n,hn,hb⟩ := hs 0 0 x.property y.property (.inr ⟨j,h'⟩)
  exact (fixed_end (ha := hd x.property) (hb := hd y.property) hn).mono (by omega)

end Existence.Nine.Paths
