module

public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# A small checker for pairwise distinct labels

One left-to-right pass suffices. The key can be any natural-valued
function. Collisions can only cause rejection of the certificate.
-/

namespace Poly.Distinct

def test : ℕ → List ℕ → Bool
  | _, [] => true
  | used, k :: ls => !(used.testBit k) && test (used ||| (1 <<< k)) ls

theorem sound {ls : List ℕ} {used : ℕ} (h : test used ls) :
    ls.Nodup ∧ ∀ k ∈ ls, used.testBit k = false := by
  induction ls generalizing used with
  | nil => simp
  | cons a l ih =>
    simp only [test, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hl,ha⟩ := ih h.2
    simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.shiftLeft_eq, Nat.one_mul] at ha
    refine ⟨List.nodup_cons.mpr ⟨fun e => ?_,hl⟩,?_⟩
    · have := (ha a e).2
      simp [Nat.testBit_two_pow_self] at this
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact h.1
      · exact (ha k hk).1

def table {α : Type*} {m n : ℕ} (key : α → ℕ) (f : Fin m × Fin n → α) : Bool :=
  test 0 (List.ofFn ((key ∘ f) ∘ finProdFinEquiv.symm))

theorem injective {α : Type*} {m n : ℕ} (key : α → ℕ) {f : Fin m × Fin n → α}
    (h : table key f) : Function.Injective f := by
  have hi := (Equiv.injective_comp finProdFinEquiv.symm (key ∘ f)).mp
    (List.nodup_ofFn.mp (sound h).1)
  exact fun _ _ he => hi (congrArg key he)

end Poly.Distinct
