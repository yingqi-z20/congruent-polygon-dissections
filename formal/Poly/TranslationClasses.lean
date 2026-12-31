module

public import Poly.TranslationTiling
public import Poly.Euclidean

@[expose] public section

/-! Count actual translation classes, without a choice of orientations.
The last theorem uses the Euclidean polygon and vertex-list model. -/

noncomputable section
namespace Poly.Translation
open Hepta Set

variable {n k p : ℕ} {ι : Type*}

def relation (A : ι → Set ℂ) : Setoid ι where
  r i j := ∃ t : ℂ, shift t (A i) = A j
  iseqv := by
    constructor
    · intro i
      exact ⟨0,shift_zero _⟩
    · rintro i j ⟨t,h⟩
      exact ⟨-t,by rw [← h,shift_shift,neg_add_cancel,shift_zero]⟩
    · rintro i j l ⟨t,h⟩ ⟨s,e⟩
      exact ⟨s+t,by rw [← shift_shift,h,e]⟩

def count (A : ι → Set ℂ) := Nat.card (Quotient (relation A))
def sizeAt (A : ι → Set ℂ) (i : ι) := Nat.card {j // ∃ t : ℂ, shift t (A j) = A i}

/-- The translation classes are taken on the actual placed sets, including
any symmetries of their shapes. -/
theorem count_and_pieces [Fintype ι] (hn : 3 ≤ n) (hp : p.Prime)
    (A : ι → Set ℂ) (hA : ∀ i, Region (A i)) (T : Tiling (frame n 1) A)
    (hm : ∀ i, p ∣ sizeAt A i) :
    bound n ≤ count A ∧ p * bound n ≤ Fintype.card ι := by
  classical
  let C := Quotient (relation A)
  let : Fintype C := Fintype.ofFinite _
  let f : ι → C := Quotient.mk (relation A)
  let Q (a : C) := A a.out
  have he (i) : ∃ t, shift t (Q (f i)) = A i := Quotient.exact (Quotient.out_eq (f i))
  choose t ht using he
  have hT : Tiling (frame n 1) (fun i => shift (t i) (Q (f i))) := by
    simp_rw [ht]
    exact T
  have hf : Function.Surjective f := Quotient.mk_surjective
  have hd (a) : p ∣ mult f a := by
    obtain ⟨i,rfl⟩ := hf a
    have e : mult f (f i) = sizeAt A i :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun j => by
        change f j = f i ↔ (relation A).r j i
        exact ⟨Quotient.exact,Quotient.sound⟩))
    rw [e]
    exact hm i
  have hQ (a) : Region (Q a) := hA _
  have hc : count A = Fintype.card C := Nat.card_eq_fintype_card
  rw [hc]
  exact ⟨classes hn hp f Q t hQ hT hd,pieces hn hp f Q t hQ hT hd hf⟩

theorem dissection (D : Dissection n k) (hn : 3 ≤ n) (hp : p.Prime)
    (hm : ∀ i, p ∣ sizeAt D.part i) :
    bound n ≤ count D.part ∧ p * bound n ≤ k := by
  simpa only [Fintype.card_fin] using count_and_pieces hn hp D.part D.region D.tiling hm

/-- In particular the multiplicity patterns 6, 4+2, 3+3 and 2+2+2
are all impossible, since none has coprime multiplicities. -/
theorem pentagon_six (D : Dissection 5 6) (hp : p.Prime) :
    ¬ ∀ i, p ∣ sizeAt D.part i := by
  intro hm
  have h := (dissection D (by decide) hp hm).2
  rw [bound_five] at h
  have := hp.two_le
  omega

/-- Two triples of translates are impossible even for unrelated prototypes. -/
theorem pentagon_triples (Q : Bool → Set ℂ) (t : Bool → Fin 3 → ℂ)
    (hQ : ∀ b, Region (Q b)) :
    ¬ Tiling (frame 5 1) (fun w : Bool × Fin 3 => shift (t w.1 w.2) (Q w.1)) := by
  intro h
  have he (b : Bool) : mult (Prod.fst : Bool × Fin 3 → Bool) b = 3 := by
    refine (Nat.card_congr (β := Fin 3)
      ⟨fun w => w.val.2,fun i => ⟨(b,i),rfl⟩,?_,fun _ => rfl⟩).trans (Nat.card_fin _)
    rintro ⟨⟨a,i⟩,rfl⟩
    rfl
  have hb := classes (by decide : 3 ≤ 5) Nat.prime_three Prod.fst Q
    (fun w : Bool × Fin 3 => t w.1 w.2) hQ h (fun b => by rw [he])
  rw [bound_five] at hb
  exact (by decide : ¬ 4 ≤ Fintype.card Bool) hb

theorem coordinates_add (x y : Plane) : coords (x+y) = coords x + coords y :=
  map_add Complex.orthonormalBasisOneI.repr.symm x y

/-- Direct version over the original Euclidean plane. The shift acts on
the entire polygonal union and the hypotheses refer to closed-set coverage. -/
theorem euclidean {r : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (m : Fin r → ℕ) (Q : Fin r → Set Plane) (t : (i : Fin r) → Fin (m i) → Plane)
    (hQ : ∀ i, Polygonal (Q i))
    (hc : (⋃ w : (i : Fin r) × Fin (m i), (fun x => t w.1 w.2 + x) '' Q w.1) = polygon n)
    (ha : Pairwise fun w v : (i : Fin r) × Fin (m i) =>
      Disjoint (interior ((fun x => t w.1 w.2 + x) '' Q w.1))
               (interior ((fun x => t v.1 v.2 + x) '' Q v.1)))
    (hm : ∀ i, p ∣ m i) : bound n ≤ r := by
  apply prototypes hn hp m (fun i => coords '' Q i) (fun i j => coords (t i j))
    (fun i => (hQ i).transfer.1) _ hm
  have e (i j) : shift (coords (t i j)) (coords '' Q i) =
      coords '' ((fun x => t i j + x) '' Q i) := by
    simp only [shift,image_image,coordinates_add]
  constructor
  · simp_rw [e]
    rw [← image_iUnion,hc,coords_polygon (by omega)]
  · intro i j hij
    rw [e,e,← iso_int,← iso_int,disjoint_image_iff coords.injective]
    exact ha hij

end Poly.Translation
