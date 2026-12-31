module

public import Poly.HexPlaneMissing
public import Poly.HexStripImage
public import Poly.HexGridTriangle

@[expose] public section

/-!
# Comparing two consecutive arrows in corresponding copies

For tiles of types W→U and U→V, resolve the displacement from the first
anchor to an endpoint of the second tile into the two U-length sides.
The coefficient of the U-axis is unchanged under any common isometry.
The remaining lifted contributions are on the q-grid. Coprimality makes
the U-coordinate of the endpoint invariant modulo one, up to sign.
-/

noncomputable section
namespace Poly.HexArrows
open HexStrip Set
open Hepta hiding edge

variable {ι : Type*} [Fintype ι] {T : Paving (2*3) ι} {A : T.Axes}
variable {p q : ℕ} {i j l : Axis} {t s : ι} {z : ℂ}

private theorem axis_sum : edge (0 : Axis) + edge (2 : Axis) = edge (1 : Axis) := by
  have h : (root (2*3))^2 = root (2*3)-1 := HexRigid.omega_sq
  simp only [edge,dir,Fin.val_zero,Fin.val_one,show (2 : Axis).val = 2 from rfl,pow_zero,pow_one,h]
  ring

private theorem height_pair (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    height (edge l) (edge j) = height (edge l) (edge i) ∨
      height (edge l) (edge j) = -height (edge l) (edge i) := by
  have h := congrArg (height (edge l)) axis_sum
  rw [map_add] at h
  have hf : ∀ a : Axis, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hf i with rfl|rfl|rfl <;> rcases hf j with rfl|rfl|rfl <;>
    rcases hf l with rfl|rfl|rfl <;> try contradiction
  all_goals
    simp only [height_self] at h
    first | exact .inl (by linarith) | exact .inr (by linarith)

private theorem sum_three (f : Axis → ℂ) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (∑ a, f a) = f i + f j + f l := by
  rw [Fin.sum_univ_three]
  have hf : ∀ a : Axis, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hf i with rfl|rfl|rfl <;> rcases hf j with rfl|rfl|rfl <;>
    rcases hf l with rfl|rfl|rfl <;> first | contradiction | abel

private theorem height_lift (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hz : z ∈ frame (2*3) 1) (T : Paving (2*3) ι) :
    height (edge l) (z-1) =
      X T i z * height (edge l) (edge i) + X T j z * height (edge l) (edge j) := by
  rw [← T.lift_recover le_rfl hz,Paving.reconstruct,sum_three _ hij hil hjl]
  simp only [map_add,map_smul,height_self,smul_eq_mul,mul_zero,add_zero]
  rfl

namespace Grid

variable (H : Grid A p q)
include H

private theorem chain_ne (link : A.V s = A.U t) :
    A.U t ≠ A.U s ∧ A.V t ≠ A.U s := by
  refine ⟨link ▸ (A.distinct s).symm,fun he => ?_⟩
  exact H.asymmetric (i := A.U t) (j := A.V t) ⟨t,rfl,rfl⟩ ⟨s,he.symm,link⟩

theorem coefficient (link : A.V s = A.U t) (z : ℂ) :
    ∃ a b : ℝ, z - T.p s = a • T.u t + b • T.u s := by
  have ht : height (T.u s) (T.u t) ≠ 0 := by
    rw [A.u_eq s,height_scale_axis]
    exact div_ne_zero (mt (A.height_u le_rfl _ _).mp (H.chain_ne link).1.symm) (A.ha s)
  let a := height (T.u s) (z - T.p s) / height (T.u s) (T.u t)
  have h : height (T.u s) (z - T.p s) = height (T.u s) (a • T.u t) := by
    rw [map_smul,smul_eq_mul,show a * height (T.u s) (T.u t) = _ from div_mul_cancel₀ _ ht]
  exact ⟨a,(height_eq (T.hu s)).mp h⟩

theorem remainder (link : A.V s = A.U t) {a b : ℝ}
    (hd : T.p t - T.p s = a • T.u t + b • T.u s) :
    OnGrid q (X T (A.U t) (T.p t) - a * A.a t) := by
  obtain ⟨hil,hjl⟩ := H.chain_ne link
  have hij := A.distinct t
  have hn := mt (edge_height_eq le_rfl (A.U s) (A.U t)).mp hil.symm
  have hl := H.grid_v s
  rw [link] at hl
  have hr := H.grid_right (i := A.U t) (j := A.V t) ⟨t,rfl,rfl⟩ s (.inr link.symm)
  have hm (l : ι) := T.sub l (para_vertices _ _ _).1
  have e := congrArg (height (edge (A.U s))) hd
  rw [show T.p t - T.p s = T.p t - 1 - (T.p s - 1) by abel,map_sub,
    height_lift hij hil hjl (hm t) T,height_lift hij hil hjl (hm s) T,
    A.u_eq t,A.u_eq s] at e
  simp only [map_add,map_smul,height_self,smul_eq_mul,mul_zero,add_zero] at e
  rcases height_pair hij hil hjl with h|h <;> rw [h] at e
  · have eq : X T (A.U t) (T.p t) - a * A.a t =
        X T (A.U t) (T.p s) - (X T (A.V t) (T.p t) - X T (A.V t) (T.p s)) := by
      apply mul_right_cancel₀ hn
      linear_combination e
    rw [eq]
    exact hl.sub ((H.grid_v t).sub hr)
  · have eq : X T (A.U t) (T.p t) - a * A.a t =
        X T (A.U t) (T.p s) + (X T (A.V t) (T.p t) - X T (A.V t) (T.p s)) := by
      apply mul_right_cancel₀ hn
      linear_combination e
    rw [eq]
    exact hl.add ((H.grid_v t).sub hr)

theorem transfer {s' t' : ι} (link : A.V s = A.U t) (link' : A.V s' = A.U t')
    (g : ℂ ≃ₗᵢ[ℝ] ℂ) (hx : g (T.p t - T.p s) = T.p t' - T.p s')
    (ht : g (T.u t) = T.u t') (hs : g (T.u s) = T.u s') (c : ℝ) (hc : c = 0 ∨ c = 1) :
    OnGrid 1 (X T (A.U t) (T.p t) + c * A.a t) ↔
    OnGrid 1 (X T (A.U t') (T.p t') + c * A.a t') := by
  obtain ⟨a,b,he⟩ := H.coefficient link (T.p t)
  have he' := congrArg g he
  rw [hx,map_add,map_smul,map_smul,ht,hs] at he'
  have hq := H.remainder link he
  have hq' := H.remainder link' he'
  have hp (u : ι) : OnGrid p (X T (A.U u) (T.p u) + c * A.a u) := by
    rcases hc with rfl|rfl
    · simpa using H.grid_u u
    · rw [one_mul]
      exact (H.grid_u u).add (OnGrid.length (H.ha u))
  have eq : |A.a t| = |A.a t'| :=
    mul_left_cancel₀ (by exact_mod_cast H.hp.ne' : (p:ℝ) ≠ 0) ((H.ha t).trans (H.ha t').symm)
  rcases abs_eq_abs.mp eq with e|e
  · have hs' := hq.sub hq'
    rw [e] at hs'
    have heq : X T (A.U t) (T.p t) + c * A.a t -
        (X T (A.U t') (T.p t') + c * A.a t') =
        X T (A.U t) (T.p t) - a * A.a t' - (X T (A.U t') (T.p t') - a * A.a t') := by
      rw [e]; ring
    rw [← heq] at hs'
    have h := OnGrid.coprime H.cop ((hp t).sub (hp t')) hs'
    exact ⟨fun h₁ => by simpa using h₁.sub h,fun h₂ => by simpa using h.add h₂⟩
  · have hs' := hq.add hq'
    rw [e] at hs'
    have heq : X T (A.U t) (T.p t) + c * A.a t +
        (X T (A.U t') (T.p t') + c * A.a t') =
        X T (A.U t) (T.p t) - a * -A.a t' + (X T (A.U t') (T.p t') - a * A.a t') := by
      rw [e]; ring
    rw [← heq] at hs'
    have h := OnGrid.coprime H.cop ((hp t).add (hp t')) hs'
    exact ⟨fun h₁ => by simpa using h.sub h₁,fun h₂ => by simpa using h.sub h₂⟩

end Grid
end Poly.HexArrows
