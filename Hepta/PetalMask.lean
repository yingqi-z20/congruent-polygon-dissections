module
public import Hepta.PetalLogic

@[expose] public section
namespace Hepta.Petal


structure Mask where
  yes : ℕ
  no : ℕ

namespace Mask
def empty : Mask := ⟨0,0⟩

def Fits (m : Mask) (n : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ i, (m.yes.testBit i → i<n ∧ f i = true) ∧ (m.no.testBit i → i<n ∧ f i = false)

theorem initial (f : ℕ → Bool) (n : ℕ) : empty.Fits n f := by simp [Fits,empty]

def mark (m : Mask) (i : ℕ) (b : Bool) : Mask :=
  if b then ⟨m.yes ||| 2^i,m.no⟩ else ⟨m.yes,m.no ||| 2^i⟩

theorem Fits.mark {m : Mask} {f : ℕ → Bool} {n i : ℕ} {b : Bool}
    (hm : m.Fits n f) (h : i<n) (he : f i=b) : (m.mark i b).Fits n f := by
  intro j
  cases b <;> simp only [Mask.mark, Bool.false_eq_true,↓reduceIte,Nat.testBit_or,
    Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] <;> specialize hm j <;> grind

def accepts (m : Mask) (x : ℕ) := ((x &&& m.yes) == m.yes) && ((x &&& m.no) == 0)

theorem Fits.pass {m : Mask} {n t : ℕ} {f : ℕ → Bool} (hm : m.Fits n f)
    (h : ∀ i < n, t.testBit i = f i) : m.accepts t := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases he : m.yes.testBit i
    · simp
    · obtain ⟨hh,hf⟩ := (hm i).1 he
      rw [h i hh,hf]; rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases he : m.no.testBit i
    · simp
    · obtain ⟨hh,hf⟩ := (hm i).2 he
      simp [h i hh,hf]

end Mask

structure Info where
  q : Mask
  a : Mask
  b : Mask
  p : Mask

namespace Info

def empty : Info := ⟨.empty,.empty,.empty,.empty⟩

def Holds (z : Info) (n : ℕ) (s : State) : Prop :=
  z.q.Fits (2*n) s.q ∧ z.a.Fits n s.a ∧ z.b.Fits n s.b ∧ z.p.Fits n s.p

theorem initial (s : State) (n : ℕ) : empty.Holds n s :=
  ⟨Mask.initial _ _,Mask.initial _ _,Mask.initial _ _,Mask.initial _ _⟩

def occupied (z : Info) : Mask :=
  ⟨z.p.yes &&& z.a.no &&& z.b.no,z.p.no ||| z.a.yes ||| z.b.yes⟩

def conflict (z : Info) : ℕ :=
  (z.a.yes &&& z.a.no) ||| (z.b.yes &&& z.b.no) ||| (z.p.yes &&& z.p.no) |||
  (z.a.yes &&& z.b.yes) ||| (z.p.no &&& (z.a.yes ||| z.b.yes))

variable {z : Info} {s : State} {n : ℕ} {y : ℕ}

def Compatible (s : State) (n y : ℕ) := ∀ k < n,
  (y.testBit k).toNat + (s.a k).toNat + (s.b k).toNat = (s.p k).toNat

theorem Holds.none (h : z.Holds n s) (hy : Compatible s n y) : z.conflict = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [conflict,Nat.testBit_or,Nat.testBit_and,Nat.zero_testBit]
  have ha := h.2.1 i
  have hb := h.2.2.1 i
  have hp := h.2.2.2 i
  by_cases hi : i<n
  · specialize hy i hi
    have h₁ : (s.p i).toNat ≤ 1 := by cases s.p i <;> decide
    have h₂ : (s.p i = false → (s.p i).toNat = 0) := fun h => by rw [h]; rfl
    have h₃ : (s.a i = true → (s.a i).toNat = 1) := fun h => by rw [h]; rfl
    have h₄ : (s.b i = true → (s.b i).toNat = 1) := fun h => by rw [h]; rfl
    grind
  · grind

theorem Holds.occ (h : z.Holds n s) (hy : Compatible s n y) : z.occupied.accepts y := by
  have hh : z.occupied.Fits n y.testBit := by
    intro i
    have ha := h.2.1 i
    have hb := h.2.2.1 i
    have hp := h.2.2.2 i
    simp only [occupied,Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      obtain ⟨hi,h₁⟩ := hp.1 u
      have he := hy i hi
      rw [h₁,(ha.2 v).2,(hb.2 w).2] at he
      exact ⟨hi,by cases hb : y.testBit i <;> rw [hb] at he ; contradiction⟩
    · intro t
      have hi : i<n := by grind
      refine ⟨hi,?_⟩
      have he := hy i hi
      have h₁ : (s.p i).toNat ≤ 1 := by cases s.p i <;> decide
      have h₂ : (s.p i = false → (s.p i).toNat = 0) := fun h => by rw [h]; rfl
      have h₃ : (s.a i = true → (s.a i).toNat = 1) := fun h => by rw [h]; rfl
      have h₄ : (s.b i = true → (s.b i).toNat = 1) := fun h => by rw [h]; rfl
      have h₅ : (y.testBit i = true → (y.testBit i).toNat = 1) := fun h => by rw [h]; rfl
      grind
  exact hh.pass (fun _ _ => rfl)

def impossible (z : Info) (table : List (ℕ × ℕ)) :=
  z.conflict != 0 || table.all fun v => !(z.q.accepts v.1 && z.occupied.accepts v.2)

theorem sound {table : List (ℕ × ℕ)} (ht : Complete n table)
    (hs : Law n s) (hz : z.Holds n s) (h : z.impossible table) : False := by
  obtain ⟨v,hv,hq,hy⟩ := hs.entry ht
  rw [impossible,hz.none hy,bne_self_eq_false,Bool.false_or] at h
  have g := List.all_eq_true.mp h v hv
  rw [hz.1.pass hq,hz.occ hy] at g
  contradiction

end Info
end Hepta.Petal

