module

public import Rounding.CutoffWeight

@[expose] public section

/-! Layers of thickness R+1. Give a nonempty summand its least occupied
layer. Every edge of that summand is either in that layer or the next. -/

noncomputable section
namespace Rounding.Cutoff
open scoped Classical
variable {d : ℕ} {V E : Type}

theorem layer_exists (P R : ℕ) (x : Grid d) :
    ∃ j : ℕ, x ∈ box 0 (P+(R+1)*j) := by
  let m := Finset.univ.sup fun i => (x i).natAbs
  refine ⟨m,mem_box.mpr ?_⟩
  intro i
  have h : (x i).natAbs ≤ m := Finset.le_sup (f := fun i => (x i).natAbs)
    (Finset.mem_univ i)
  rw [Pi.zero_apply,sub_zero,← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (h.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos R)).trans
    (Nat.le_add_left _ _)))

def layer (P R : ℕ) (x : Grid d) : ℕ := Nat.find (layer_exists P R x)

theorem layer_mem (P R : ℕ) (x : Grid d) : x ∈ box 0 (P+(R+1)*layer P R x) :=
  Nat.find_spec (layer_exists _ _ _)

theorem layer_core {P : ℕ} (R : ℕ) {x : Grid d} (hx : x ∈ box 0 P) :
    layer P R x = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.find_min' (layer_exists P R x) (by simpa using hx)

theorem layer_next (P : ℕ) {R : ℕ} {x y : Grid d} (hy : y ∈ box x R) :
    layer P R y ≤ layer P R x + 1 := by
  apply Nat.find_min' (layer_exists P R y)
  apply mem_box.mpr
  intro i
  have h₁ := mem_box.mp (layer_mem P R x) i
  have h₂ := mem_box.mp hy i
  rw [abs_le] at h₁ h₂
  rw [abs_le,Nat.mul_succ]
  constructor <;> omega

theorem layer_window {P R H t : ℕ} {x : Grid d} {j : ℕ} (hw : weight H t j ≠ 0)
    (hx : layer P R x ≤ j+1) : x ∈ box 0 (P+(R+1)*(H*t+4)) := by
  have h := weight_support hw
  have e : layer P R x ≤ H*t+4 := by omega
  exact mem_box.mpr fun i => (mem_box.mp (layer_mem P R x) i).trans
    (Int.ofNat_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left (R+1) e) P))

theorem first_layer (P R : ℕ) (S : Finset E) (x : E → Grid d) (u : E → ℝ)
    (h : ∀ e ∈ S, ∀ e' ∈ S, u e ≠ 0 → u e' ≠ 0 → x e' ∈ box (x e) R) :
    ∃ j : ℕ, ∀ e ∈ S, u e ≠ 0 → j ≤ layer P R (x e) ∧ layer P R (x e) ≤ j+1 := by
  by_cases he : ∃ j, ∃ e ∈ S, u e ≠ 0 ∧ layer P R (x e) = j
  · obtain ⟨a,ha,hna,hj⟩ := Nat.find_spec he
    refine ⟨Nat.find he,?_⟩
    intro b hb hnb
    refine ⟨Nat.find_min' he ⟨b,hb,hnb,rfl⟩,?_⟩
    rw [← hj]
    exact layer_next P (h _ ha _ hb hna hnb)
  · exact ⟨0,fun e he' hn => (he ⟨_,e,he',hn,rfl⟩).elim⟩

end Rounding.Cutoff
