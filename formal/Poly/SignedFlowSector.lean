module

public import Poly.SignedFlowTransfer

@[expose] public section

/-! An equivariant sector selector away from a finite family of lines.
The selection only consults signs of affine tests, even on ties. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Complex Hepta Winding
open scoped Classical ComplexConjugate

def pick {α : Type*} (a : α) (P : α → Prop) : α :=
  if h : ∃ i, P i then h.choose else a

theorem pick_spec {α : Type*} (a : α) {P : α → Prop} (h : ∃ i, P i) : P (pick a P) := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

variable {n : ℕ} [NeZero n]

def wins (i : Fin n) (x : ℂ) := ∀ j : Fin n, (rot (-j)*x).re ≤ (rot (-i)*x).re

def angle (n : ℕ) [NeZero n] (x : ℂ) : Fin n := pick 0 (fun i => wins i x)

theorem wins_angle (x : ℂ) : wins (angle n x) x := by
  apply pick_spec (0:Fin n) (P := fun i => wins i x)
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => (rot (-j)*x).re)
    Finset.univ_nonempty
  exact ⟨i,fun j => h j (Finset.mem_univ j)⟩

theorem wins_rot (r i : Fin n) (x : ℂ) : wins (r+i) (rot r*x) ↔ wins i x := by
  have he (j : Fin n) : rot (-(r+j))*(rot r*x) = rot (-j)*x := by
    rw [← mul_assoc,← rot_add,show -(r+j)+r = -j by abel]
  constructor
  · intro h j
    simpa only [he] using h (r+j)
  · intro h j
    obtain ⟨k,rfl⟩ := (Equiv.addLeft r).surjective j
    change (rot (-(r+k))*(rot r*x)).re ≤ _
    rw [he,he]
    exact h k

def unique (n : ℕ) [NeZero n] (x : ℂ) := ∀ i j : Fin n, wins i x → wins j x → i=j

private def axis (i j : Fin n) := conj (rot (-i)-rot (-j))*(-I)

omit [NeZero n] in
private theorem axis_det (i j : Fin n) (x : ℂ) :
    det (axis i j) x = (rot (-i)*x).re - (rot (-j)*x).re := by
  simp [axis,det]
  ring

theorem off_unique (n : ℕ) [NeZero n] : Off (unique n) := by
  unfold unique
  apply Off.all
  intro i
  apply Off.all
  intro j
  by_cases h : i = j
  · exact Off.of_all (fun _ _ _ => h)
  have ha : axis i j ≠ 0 := by
    apply mul_ne_zero _ (neg_ne_zero.mpr I_ne_zero)
    rw [map_ne_zero_iff _ (starRingEnd ℂ).injective]
    exact sub_ne_zero.mpr fun e => h (neg_injective (rot_inj e))
  apply (Off.line 0 ha).mono
  intro x hx hi hj
  rw [sub_zero,axis_det] at hx
  exact False.elim (hx (sub_eq_zero.mpr (le_antisymm (hj i) (hi j))))

theorem angle_rot {x : ℂ} (hx : unique n x) (r : Fin n) :
    angle n (rot r*x) = r + angle n x := by
  let i := angle n (rot r*x)
  have h : wins (-r+i) x := by
    rw [← wins_rot r,add_neg_cancel_left]
    exact wins_angle _
  have h' := hx _ _ h (wins_angle _)
  rw [← h',add_neg_cancel_left]

omit [NeZero n] in
theorem cost_wins (i : Fin n) : Cost n (wins i) := by
  have h : Cost (Fintype.card (Fin n)*1)
      (fun x j => 0 ≤ eval (axis i j,0) x) := Cost.family fun j => cost_single (axis i j,0)
  rw [Fintype.card_fin,mul_one] at h
  apply h.derive
  intro x y e
  apply propext
  apply forall_congr'
  intro j
  simpa only [eval,axis_det,add_zero,sub_nonneg] using iff_of_eq (congrFun e j)

theorem angle_cost (n : ℕ) [NeZero n] : Cost (n*n) (angle n) := by
  have h := Cost.family (fun i : Fin n => cost_wins i)
  rw [Fintype.card_fin] at h
  exact h.derive (fun _ _ e => congrArg (pick (0:Fin n)) e)

theorem wedge_iff (i : Fin n) (z : ℂ) :
    wins (0:Fin n) ((rot i)⁻¹*z) ↔ wins i z := by
  rw [← rot_neg,← neg_add_cancel i,wins_rot]

end Poly.Signed.Flow
