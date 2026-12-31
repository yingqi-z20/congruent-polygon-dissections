module

public import Poly.SignedDilation

@[expose] public section

/-! The cyclotomic coefficient ring and the adjoint identity for B.
The generator case rotates a whole parallelogram. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex
open scoped ComplexConjugate

def coeff (n : ℕ) : Subring ℂ := Subring.closure {root n}

/-- The additive subgroup t ℤ[ζ]. It need not be discrete in the plane. -/
def lattice (n : ℕ) (t : ℂ) : AddSubgroup ℂ :=
  (coeff n).toAddSubgroup.map (AddMonoidHom.mulLeft t)

def Stable (n : ℕ) (Γ : AddSubgroup ℂ) : Prop := ∀ ⦃x : ℂ⦄, x ∈ Γ → root n*x ∈ Γ

variable {Γ : AddSubgroup ℂ} {R : AddSubgroup Fn} {x y u v t D : ℂ} {n : ℕ}

theorem root_mem (n : ℕ) : root n ∈ coeff n := Subring.subset_closure (mem_singleton _)

theorem coeff_conj (hn : 0 < n) (h : x ∈ coeff n) : conj x ∈ coeff n := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain rfl : x = root n := hx
    rw [Boards.Mesh.conj_root,← Boards.Mesh.previous_power hn]
    exact (coeff n).pow_mem (root_mem n) _
  | zero => simp
  | one => simp
  | neg _ _ ih => rw [map_neg]; exact (coeff n).neg_mem ih
  | add _ _ _ _ ih ig => rw [map_add]; exact (coeff n).add_mem ih ig
  | mul _ _ _ _ ih ig => rw [map_mul]; exact (coeff n).mul_mem ih ig

theorem lattice_mem (h : D ∈ coeff n) (t : ℂ) : t*D ∈ lattice n t :=
  AddSubgroup.mem_map_of_mem (AddMonoidHom.mulLeft t) (K := (coeff n).toAddSubgroup) h

theorem lattice_stable (n : ℕ) (t : ℂ) : Stable n (lattice n t) := by
  intro x hx
  obtain ⟨D,hD,rfl⟩ := AddSubgroup.mem_map.mp hx
  change root n*(t*D) ∈ lattice n t
  rw [mul_left_comm]
  exact lattice_mem ((coeff n).mul_mem (root_mem n) hD) t

theorem Stable.mul (hs : Stable n Γ) (h : D ∈ coeff n) (hx : x ∈ Γ) : D*x ∈ Γ := by
  induction h using Subring.closure_induction generalizing x with
  | mem u hu =>
    obtain rfl : u = root n := hu
    exact hs hx
  | zero => rw [zero_mul]; exact Γ.zero_mem
  | one => rwa [one_mul]
  | neg _ _ ih => rw [neg_mul]; exact Γ.neg_mem (ih hx)
  | add _ _ _ _ ih ig => rw [add_mul]; exact Γ.add_mem (ih hx) (ig hx)
  | mul _ _ _ _ ih ig => rw [mul_assoc]; exact ih (ig hx)

/-- Membership is exactly a finite integer combination of the allowed steps. -/
theorem lattice_eq (n : ℕ) (t : ℂ) :
    lattice n t = AddSubgroup.closure (range (fun j : ℕ => t*root n^j)) := by
  let L := AddSubgroup.closure (range (fun j : ℕ => t*root n^j))
  have ht (j : ℕ) : t*root n^j ∈ L := AddSubgroup.subset_closure ⟨j,rfl⟩
  have hs : Stable n L := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ hu =>
      obtain ⟨j,rfl⟩ := hu
      rw [mul_left_comm,← pow_succ']
      exact ht _
    | zero => rw [mul_zero]; exact L.zero_mem
    | neg _ _ ih => rw [mul_neg]; exact L.neg_mem ih
    | add _ _ _ _ ih ig => rw [mul_add]; exact L.add_mem ih ig
  apply le_antisymm
  · intro x hx
    obtain ⟨D,hD,rfl⟩ := AddSubgroup.mem_map.mp hx
    change t*D ∈ L
    rw [mul_comm]
    exact hs.mul hD (by simpa only [pow_zero,mul_one] using ht 0)
  · apply (AddSubgroup.closure_le _).mpr
    exact range_subset_iff.mpr (fun j => lattice_mem ((coeff n).pow_mem (root_mem n) j) t)

theorem B_turn (hr : turns n ≤ R) (j : ℕ) (u v : ℂ) :
    B R (root n^j*u) (root n^j*v) = B R u v := by
  have h (x y : ℂ) : T R (root n^j*x) (root n^j*y) = T R x y := by
    simpa only [T,mul_zero,mul_add] using A_turn hr j 0 x (x+y)
  rw [B,B,h,h]

/-- Equation (1) of the signed-dissection argument. -/
theorem B_transfer (hm : moves Γ n ≤ R) (hn : 0 < n) (hs : Stable n Γ)
    (hD : D ∈ coeff n) (hu : u ∈ Γ) (hv : v ∈ Γ) :
    B R (D*u) v = B R u (conj D*v) := by
  have ht := moves_trans hm
  induction hD using Subring.closure_induction generalizing u v with
  | mem x hx =>
    obtain rfl : x = root n := hx
    have h := B_turn (moves_turns hm) 1 u (conj (root n)*v)
    have hq : root n * conj (root n) = 1 := by
      rw [Boards.Mesh.conj_root,mul_inv_cancel₀ (sec_root_ne _)]
    rw [pow_one,← mul_assoc (root n) (conj (root n)),hq,one_mul] at h
    exact h
  | zero => simp
  | one => simp
  | neg x hx ih =>
    rw [neg_mul,map_neg,neg_mul,B_neg_left ht (hs.mul hx hu) hv,
      B_neg_right ht hu (hs.mul (coeff_conj hn hx) hv),ih hu hv]
  | add x y hx _ ih ig =>
    rw [add_mul,map_add,add_mul,B_add_left ht (hs.mul hx hu) hv,
      B_add_right ht hu (hs.mul (coeff_conj hn hx) hv),ih hu hv,ig hu hv]
  | mul x y hx hy ih ig =>
    rw [mul_assoc,ih (hs.mul hy hu) hv,ig hu (hs.mul (coeff_conj hn hx) hv),
      map_mul,mul_comm (conj x) (conj y),mul_assoc]

end Poly.Signed
