module

public import Rounding.AverageMoment

/-! Finite rearrangement of the double translation average. Only lifted
steps in the specified finite support need to be inspected. -/

@[expose] public section
noncomputable section

namespace Rounding.Average
variable {d : ℕ}

theorem sum_neg (r : ℕ) (f : Grid d → ℝ) :
    ∑ v ∈ box (0 : Grid d) r, f v = ∑ v ∈ box (0 : Grid d) r, f (-v) := by
  have h (v : Grid d) (hv : v ∈ box 0 r) : -v ∈ box 0 r := by
    simpa only [mem_box,Pi.neg_apply,Pi.zero_apply,sub_zero,abs_neg] using hv
  exact Finset.sum_bij' (fun v _ => -v) (fun v _ => -v) h h
    (fun v _ => neg_neg v) (fun v _ => neg_neg v) (fun v _ => congrArg f (neg_neg v).symm)

theorem double_neg (r : ℕ) (f : Grid d → ℝ) :
    ∑ v ∈ box (0 : Grid d) r, ∑ w ∈ box (0 : Grid d) r, f (v+w) =
    ∑ v ∈ box (0 : Grid d) r, ∑ w ∈ box (0 : Grid d) r, f (-(v+w)) := by
  rw [sum_neg r (fun v => ∑ w ∈ box (0 : Grid d) r, f (v+w))]
  apply Finset.sum_congr rfl
  intro v _
  rw [sum_neg r (fun w => f (-v+w))]
  simp only [neg_add]

theorem regroup_step (v q : Grid d) (r : ℕ) (X : Finset (Grid d)) (f : Grid d → ℝ)
    (hs : ∀ w ∈ box (0 : Grid d) r, f (q + -(v+w)) ≠ 0 → q + -(v+w) ∈ X) :
    ∑ w ∈ box (0 : Grid d) r, f (q + -(v+w)) =
      ∑ x ∈ X, if q ∈ box (x+v) r then f x else 0 := by
  calc
    _ = ∑ w ∈ box (0 : Grid d) r, ∑ x ∈ X,
        if x = q + -(v+w) then f x else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hn
        exact not_ne_iff.mp (fun h => hn (hs w hw h))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have e (w : Grid d) : x = q + -(v+w) ↔ w = q - (x+v) := by
        constructor
        · intro h
          subst x
          funext i
          simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
          omega
        · intro h
          subst w
          funext i
          simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
          omega
      simp_rw [e]
      rw [Finset.sum_ite_eq']
      simp only [mem_box,Pi.sub_apply,Pi.zero_apply,sub_zero]

end Rounding.Average

namespace Rounding.Graph
open Rounding.Average
variable {V E : Type} {d : ℕ} (G : Graph V E)

/-- Group by the location x of a lattice step before lifting to a. -/
theorem regroup_lifted (s : Finset E) (π : V → Grid d) (B r : ℕ)
    (U : E → Grid d → Fin d → ℝ) (T : Grid d → Fin d → E → ℝ)
    (z : E → ℝ) (a : E) (v : Grid d) (X : Finset (Grid d))
    (hs : ∀ e ∈ s, ∀ u ∈ box (0 : Grid d) B, ∀ w ∈ box (0 : Grid d) r, ∀ j,
      T (π (G.src e) + u + -(v+w)) j a ≠ 0 → π (G.src e) + u + -(v+w) ∈ X) :
    (∑ w ∈ box (0 : Grid d) r, ∑ e ∈ s, z e * G.lifted π B U T e (-(v+w)) a) =
      ∑ x ∈ X, ∑ j, G.pathMoment s π B r z U (x+v) j * T x j a := by
  let F (u : Grid d) (e : E) (j : Fin d) (x : Grid d) := z e * U e u j * T x j a
  let Y := box (0 : Grid d) B ×ˢ s
  let W := X ×ˢ (Finset.univ : Finset (Fin d))
  calc
    _ = ∑ w ∈ box (0 : Grid d) r, ∑ p ∈ Y,
          ∑ j, F p.1 p.2 j (π (G.src p.2) + p.1 + -(v+w)) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [Y, Finset.sum_product, lifted, F, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ p ∈ Y, ∑ q ∈ W, if π (G.src p.2) + p.1 ∈ box (q.1+v) r
          then F p.1 p.2 q.2 q.1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      rintro ⟨u,e⟩ hp
      obtain ⟨hu,he⟩ := Finset.mem_product.mp hp
      rw [Finset.sum_comm,Finset.sum_product,Finset.sum_comm (s := X)]
      apply Finset.sum_congr rfl
      intro j _
      apply regroup_step v (π (G.src e) + u) r X (F u e j)
      intro w hw hn
      apply hs e he u hu w hw j
      intro h
      exact hn (by unfold F; rw [h,mul_zero])
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Y,W,Finset.sum_product,pathMoment,Finset.sum_mul,ite_mul,zero_mul,F]

theorem smooth_eq_moments (s : Finset E) (π : V → Grid d) (B r : ℕ)
    (U : E → Grid d → Fin d → ℝ) (T : Grid d → Fin d → E → ℝ)
    (z : E → ℝ) (a : E) (X : Finset (Grid d))
    (hs : ∀ e ∈ s, ∀ u ∈ box (0 : Grid d) B, ∀ v ∈ box (0 : Grid d) r,
      ∀ w ∈ box (0 : Grid d) r, ∀ j,
      T (π (G.src e) + u + -(v+w)) j a ≠ 0 → π (G.src e) + u + -(v+w) ∈ X) :
    smooth s r z (G.lifted π B U T) a =
      (∑ x ∈ X, ∑ j, (∑ v ∈ box (0 : Grid d) r,
        G.pathMoment s π B r z U (x+v) j) * T x j a) / (vol d r : ℝ)^2 := by
  unfold smooth avg₂
  rw [double_neg r (fun t => ∑ e ∈ s, z e * G.lifted π B U T e t a)]
  congr 1
  have h (v : Grid d) (hv : v ∈ box (0 : Grid d) r) :=
    G.regroup_lifted s π B r U T z a v X (fun e he u hu => hs e he u hu v hv)
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

end Rounding.Graph
