module

public import Rounding.Basic

@[expose] public section

/-! Rooted coordinate charts and simultaneous greedy selection and colouring of centres. -/

noncomputable section
namespace Rounding.Cover
open scoped Classical

variable {V : Type} {A B d L : ℕ}
  {ρ : V → V → ℕ} {π : V → V → Grid d} {t : V → Fin A}

def conflict (B L : ℕ) : ℕ := 12 * B^2 * L
def J (B d : ℕ) : ℕ := (2 * (24 * B^4) + 1)^d + 1

structure Geometry (ρ : V → V → ℕ) (π : V → V → Grid d) (B : ℕ) : Prop where
  pos : 1 ≤ B
  refl : ∀ x, ρ x x = 0
  symm : ∀ x y, ρ x y = ρ y x
  tri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z
  origin : ∀ c, π c c = 0
  upper : ∀ c x y, π c y ∈ box (π c x) (B * ρ x y)
  lower : ∀ c x y m, π c y ∈ box (π c x) m → ρ x y ≤ B * (m+1)

def Initial (ρ : V → V → ℕ) (t : V → Fin A) (B L : ℕ) : Prop :=
  ∀ x y, ρ x y ≤ conflict B L → t x = t y → x = y

structure Valid (ρ : V → V → ℕ) (π : V → V → Grid d) (B L : ℕ)
    (f : V → Option (Fin (J B d))) : Prop where
  cover : ∀ x, ∃ c j, f c = some j ∧ ρ x c ≤ L
  separated : ∀ x y j k, f x = some j → f y = some k → x ≠ y → L < ρ x y
  proper : ∀ x y j, f x = some j → f y = some j → x ≠ y → conflict B L < ρ x y
  core : ∀ x y, ρ x y ≤ 1 → ∃ c j, f c = some j ∧
    π c x ∈ box 0 (2*B*L) ∧ π c y ∈ box 0 (2*B*L)
  apart : ∀ c c' j, f c = some j → f c' = some j → c ≠ c' → ∀ x y,
    π c x ∈ box 0 (4*B*L) → π c' y ∈ box 0 (4*B*L) → 1 < ρ x y
  finite : ∀ c r, {x | π c x ∈ box 0 r}.Finite

def Blocked (ρ : V → V → ℕ) (L : ℕ) (f : V → Option (Fin (J B d))) (x : V) : Prop :=
  ∃ y j, f y = some j ∧ ρ x y ≤ L

def free (ρ : V → V → ℕ) (L : ℕ) (f : V → Option (Fin (J B d))) (x : V) :
    Finset (Fin (J B d)) :=
  Finset.univ.filter fun j => ¬ ∃ y, f y = some j ∧ ρ x y ≤ conflict B L

def offer (ρ : V → V → ℕ) (L : ℕ) (f : V → Option (Fin (J B d))) (x : V) :
    Option (Fin (J B d)) :=
  if Blocked ρ L f x then none else
    if h : (free ρ L f x).Nonempty then some ((free ρ L f x).min' h) else none

/-- At each step, only vertices with the next temporary label may join the net.
They all use the same previous state and take the smallest available colour. -/
def state (B d L : ℕ) (ρ : V → V → ℕ) (t : V → Fin A) : ℕ → V → Option (Fin (J B d))
  | 0, _ => none
  | k+1, x =>
    if (t x).val = k then offer ρ L (state B d L ρ t k) x else state B d L ρ t k x

def colour (B d L : ℕ) (ρ : V → V → ℕ) (t : V → Fin A) (x : V) : Option (Fin (J B d)) :=
  state B d L ρ t A x

end Rounding.Cover
