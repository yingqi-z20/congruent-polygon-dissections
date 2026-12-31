module

public import Poly.TriGroup

@[expose] public section

/-! The ordered group of profiles (§3.1 of triangle_more/result/证明.md).
The relation R can be any reachability relation closed under the indicated
rules. The quotient identifies exactly the mutually reachable words. -/

namespace Poly.TriQuot
open TriWords Function

structure Rules (m : ℕ) (R : Word → Word → Prop) : Prop where
  flow : ∀ {u v}, Flow m u v → R u v
  trans : ∀ {u v w}, R u v → R v w → R u w
  append : ∀ {u v w z}, R u v → R w z → R (u ++ w) (v ++ z)
  add : ∀ j, R [] (run j (2*m+1))
  del : ∀ j, R (run j (2*m+1)) []

namespace Rules
variable {m : ℕ} {R : Word → Word → Prop} (H : Rules m R)

include H in
theorem refl (u : Word) : R u u := H.flow (.refl u)

def same : Setoid Word where
  r u v := R u v ∧ R v u
  iseqv := ⟨fun u => ⟨H.refl u, H.refl u⟩, fun h => h.symm,
    fun h g => ⟨H.trans h.1 g.1, H.trans g.2 h.2⟩⟩

def G : Type := Quotient H.same

def word (u : Word) : H.G := Quotient.mk H.same u

theorem word_eq {u v : Word} : H.word u = H.word v ↔ R u v ∧ R v u :=
  ⟨Quotient.exact (s := H.same), Quotient.sound (s := H.same)⟩

def product (x y : H.G) : H.G :=
  Quotient.liftOn₂ x y (fun u v => H.word (u ++ v)) fun _ _ _ _ hu hv =>
    H.word_eq.mpr ⟨H.append hu.1 hv.1, H.append hu.2 hv.2⟩

instance : Monoid H.G where
  one := H.word []
  mul := H.product
  one_mul x := Quotient.inductionOn x fun _ => rfl
  mul_one x := Quotient.inductionOn x fun u => congrArg H.word (List.append_nil u)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun u v w =>
    congrArg H.word (List.append_assoc u v w)

theorem word_nil : H.word [] = 1 := rfl
theorem word_append (u v : Word) : H.word (u ++ v) = H.word u * H.word v := rfl

def letter (j : ℤ) : H.G := H.word [j]

theorem word_cons (j : ℤ) (u : Word) : H.word (j :: u) = H.letter j * H.word u := rfl

theorem word_prod (u : Word) : H.word u = (u.map H.letter).prod := by
  induction u with
  | nil => rfl
  | cons j u ih => rw [H.word_cons, ih, List.map_cons, List.prod_cons]

theorem word_run (j : ℤ) (r : ℕ) : H.word (run j r) = H.letter j ^ r := by
  rw [H.word_prod, run, List.map_replicate, List.prod_replicate]

theorem letter_pow (j : ℤ) : H.letter j ^ (2*m+1) = 1 := by
  rw [← H.word_run, ← H.word_nil]
  exact H.word_eq.mpr ⟨H.del j, H.add j⟩

theorem letter_period : Periodic H.letter ((2*m+1:ℕ):ℤ) := by
  intro j
  have he : residue m [j + ((2*m+1:ℕ):ℤ)] = residue m [j] := by
    simp [residue, Int.add_emod_right]
  exact H.word_eq.mpr ⟨H.flow (.congr he), H.flow (.congr he.symm)⟩

theorem all_units (x : H.G) : IsUnit x := by
  induction x using Quotient.inductionOn with
  | _ u =>
    change IsUnit (H.word u)
    induction u with
    | nil => exact isUnit_one
    | cons j u ih =>
      rw [H.word_cons]
      refine IsUnit.mul ?_ ih
      exact ⟨⟨H.letter j, H.letter j ^ (2*m),
        (pow_succ' _ _).symm.trans (H.letter_pow j),
        (pow_succ _ _).symm.trans (H.letter_pow j)⟩, rfl⟩

noncomputable instance : Group H.G := groupOfIsUnit H.all_units

def below (x y : H.G) : Prop :=
  Quotient.liftOn₂ x y R fun _ _ _ _ hu hv =>
    propext ⟨fun h => H.trans hu.2 (H.trans h hv.1), fun h => H.trans hu.1 (H.trans h hv.2)⟩

instance : PartialOrder H.G where
  le := H.below
  le_refl x := Quotient.inductionOn x H.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => H.trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h g => H.word_eq.mpr ⟨h, g⟩

theorem word_le {u v : Word} : H.word u ≤ H.word v ↔ R u v := Iff.rfl

theorem of_flow {u v : Word} (h : Flow m u v) : H.word u ≤ H.word v := H.flow h

theorem left (x : H.G) {y z : H.G} : y ≤ z → x * y ≤ x * z :=
  Quotient.inductionOn₃ x y z fun u _ _ h => H.append (H.refl u) h

theorem right (x : H.G) {y z : H.G} : y ≤ z → y * x ≤ z * x :=
  Quotient.inductionOn₃ x y z fun u _ _ h => H.append h (H.refl u)

end Rules
end Poly.TriQuot
