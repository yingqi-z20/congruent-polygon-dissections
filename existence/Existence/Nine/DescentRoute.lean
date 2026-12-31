module

public import Existence.Nine.DescentTest

/-! Turn the finite descent tests into words of actual legal edges. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Descent

theorem vec_at {i : ℕ} (hi : i < 18) :
    ∃ g : H, pt (vec i) = gf g vv ∧ g • (0 : ZMod 3) = ((i % 3 : ℕ) : ZMod 3) := by
  obtain ⟨g,rfl⟩ := idx_surj i hi
  refine ⟨g, ?_, ?_⟩
  · rw [← label_eval, pt, vec, Z6.eval_smul]
    push_cast
    ring
  · rw [src_idx]
    exact ZMod.val_injective 3 (by rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod])

def Lowers (s : ZMod 3) (x : ℂ) :=
  ∃ t y n, Route s x t y n ∧ n ≤ 2 ∧ ‖y‖^2 + 1/1000 ≤ ‖x‖^2

def OnCell (s : ℕ) (x : ℂ) :=
  x ∈ P → 3/20 < ‖x‖ → Lowers s x

variable (hP : ∀ y : ℂ, y ∈ P ↔ ∀ k : ℕ, k < 9 → -cr ≤ (U^k * y).re)
include hP

theorem walk {a b c d : Z6} {x : ℂ} {s : ℕ} {r : List Leg}
    (hx : InTri (pt a) (pt b) (pt c) x) (h : ok a b c d s r = true) (hp : x + pt d ∈ P) :
    ∃ t y, Route (s : ZMod 3) (x + pt d) t y r.length ∧
      ‖y‖^2 + 1/1000 ≤ ‖x‖^2 := by
  induction r generalizing d s with
  | nil => exact ⟨_,_, Route.refl _ _, drop_at h hx⟩
  | cons l r ih =>
    obtain ⟨i,j,k⟩ := l
    simp only [ok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨hi,hj⟩,rfl⟩,ht⟩,hv⟩,hr⟩ := h
    have hp' : x + pt ((d.add (vec i)).sub (vec j)) ∈ P := by
      refine (hP _).mpr fun m hm => ?_
      have hh := shell_at hv hx m hm
      norm_num only [Nat.cast_ofNat] at hh
      linarith
    obtain ⟨gi,ei,si⟩ := vec_at hi
    obtain ⟨gj,ej,sj⟩ := vec_at hj
    obtain ⟨t,y,hy,hy'⟩ := ih hr hp'
    refine ⟨t,y,?_,hy'⟩
    rw [← si, List.length_cons]
    rw [← sj] at hy
    refine Route.step gi gj hp ?_ ?_ hp' hy
    · rw [← ei,add_assoc,← pt_add]
      exact target_at ht hx
    · rw [pt_sub,pt_add,ei,ej]
      ring

theorem cell {a b c : Z6} {s : ℕ} (r : List Leg)
    (h : ok a b c Z6.zero s r = true) (hn : r.length ≤ 2) :
    ∀ x, InTri (pt a) (pt b) (pt c) x → OnCell s x := by
  intro x hx hp _
  have h0 : x + pt Z6.zero = x := by simp [pt]
  obtain ⟨t,y,hy,hy'⟩ := walk hP hx h (by rwa [h0])
  rw [h0] at hy
  exact ⟨t,y,r.length,hy,hn,hy'⟩

end Existence.Nine.Descent
