module

public import Existence.Nine.PathGeometry

/-! The central step generates exactly the same subgroup as the original
edge step. The cubic unit is inverted using only integral combinations of
rotated vectors. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Paths
open Rounding

def central : ℂ := vv * U^7 * (U^2 + U^7)^3

private theorem unit_relation : (U^2 + U^7)^3 - 3*(U^2 + U^7) + 1 = 0 := by
  linear_combination U_cyc + (U^3 * (U^9+1) + 3*U^2 + 3*U^7) * U_pow_nine

private theorem unit_mul {s x : ℂ} (h : x ∈ cyclotomicGroup s U) :
    x * (U^2 + U^7) ∈ cyclotomicGroup s U := by
  rw [mul_comm,add_mul]
  exact AddSubgroup.add_mem _ (Existence.mul_mem (by decide) U_prim h 2)
    (Existence.mul_mem (by decide) U_prim h 7)

private theorem unit_cancel {s x : ℂ} (h : x * (U^2 + U^7) ∈ cyclotomicGroup s U) :
    x ∈ cyclotomicGroup s U := by
  let y := x * (U^2 + U^7)
  have h₃ := unit_mul (unit_mul h)
  have he : x = (y+y+y) - y*(U^2+U^7)*(U^2+U^7) := by
    unfold y
    linear_combination x * unit_relation
  exact he.symm ▸ (AddSubgroup.sub_mem _ (AddSubgroup.add_mem _
    (AddSubgroup.add_mem _ h h) h) h₃)

theorem central_mem : central ∈ Γ := by
  unfold central
  rw [pow_succ (U^2+U^7) 2,← mul_assoc,pow_two (U^2+U^7),← mul_assoc]
  exact unit_mul (unit_mul (unit_mul (mem_gen vv U 7)))

theorem old_mem : vv ∈ cyclotomicGroup central U := by
  have h : central ∈ cyclotomicGroup central U := by simpa using mem_gen central U 0
  have h' : vv * (U^2+U^7) * (U^2+U^7) * (U^2+U^7) ∈ cyclotomicGroup central U := by
    have e : U^2 * central = vv * (U^2+U^7) * (U^2+U^7) * (U^2+U^7) := by
      calc
        _ = U^9 * vv * (U^2+U^7)^3 := by unfold central; ring
        _ = _ := by rw [U_pow_nine]; ring
    rw [← e]
    exact Existence.mul_mem (by decide) U_prim h 2
  exact unit_cancel (unit_cancel (unit_cancel h'))

def gen : Γ := ⟨central,central_mem⟩

theorem generates : AddSubgroup.closure (Set.range (turn gen)) = ⊤ := by
  let L := AddSubgroup.closure (Set.range (turn gen))
  have hL : cyclotomicGroup central U ≤ L.map Γ.subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    refine AddSubgroup.mem_map.mpr ⟨turn gen j,AddSubgroup.subset_closure ⟨j,rfl⟩,?_⟩
    exact mul_comm _ _
  have h : Γ ≤ cyclotomicGroup central U := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    change vv * U ^ j ∈ cyclotomicGroup central U
    rw [mul_comm]
    exact Existence.mul_mem (by decide) U_prim old_mem j
  apply top_unique
  intro x _
  obtain ⟨b,hb,he⟩ := AddSubgroup.mem_map.mp (hL (h x.property))
  exact (show b = x from Subtype.ext he) ▸ hb

end Existence.Nine.Paths
