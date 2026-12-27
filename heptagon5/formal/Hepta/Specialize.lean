module
public import Hepta.Fiber
public import Hepta.Circulant

@[expose] public section
noncomputable section
namespace Hepta.Mirror
open Function Finset Complex
open scoped ComplexConjugate

/-- Specialize the signed system without assuming the kernel vector survives
under the naive specialization. -/
structure Projected (q : Fin 3 → Placement) (p : ℂ →+ ℂ) (m : ℕ) (x : Circle)
    (f : Circle → ℂ → ℂ) : Prop where
  finite_y : ∀ z, HasFiniteSupport (fun y => f y z)
  finite_z : ∀ y, HasFiniteSupport (f y)
  level : ∀ y, y ^ m ≠ x ^ m → ∀ z, f y z = 0
  live : ∃ y z, f y z ≠ 0
  step : ∀ b y z, ∑ i, coeff (q i) *
    f (prev b (q i) y) (z - p (shiftAt b (q i) y)) = 0

variable {q : Fin 3 → Placement} {w : Circle → Mass} {m : ℕ} {x : Circle}

theorem Signed.specialize (h : Signed q w) (hw : HasFiniteSupport w) (hl : w ≠ 0)
    (hs : ∀ y, w y ≠ 0 → y ^ m = x ^ m) (p : ℂ →+ ℂ) :
    ∃ f, Projected q p m x f := by
  classical
  have hn := Fiber.nonzero p hl
  let k := Nat.find hn
  have hlow (y) (j) (hj : j < k) (z) : Fiber.read p j z (w y) = 0 :=
    by_contra (fun e => Nat.find_min hn hj ⟨y,z,e⟩)
  refine ⟨fun y z => Fiber.read p k z (w y), fun z => hw.comp (map_zero (Fiber.read p k z)),
    fun y => Fiber.finite_read p k (w y), ?_,Nat.find_spec hn,?_⟩
  · intro y hy z
    have he : w y = 0 := by_contra (fun hh => hy (hs y hh))
    rw [he,map_zero]
  · intro b y z
    have e := congrArg (Fiber.read p k z) (h b y)
    rw [map_sum,map_zero] at e
    apply Eq.trans _ e
    apply sum_congr rfl
    intro i _
    rw [term,Fiber.sign,Fiber.shift _ _ _ _ _ (hlow _),sign_eq]

/-- Only a single translation in one orientation survives. -/
def Separates (q : Fin 3 → Placement) (p : ℂ →+ ℂ) (m : ℕ) (x : Circle) :=
  ∀ (b : Bool) (i : Fin 3) (y : Circle), y ^ m = x ^ m →
    (p ((y:ℂ) * swapConj b (q i).alignedT) ≠ 0 ↔ b = false ∧ i = 0)

theorem finite_aperiodic {f : ℂ → ℂ} (hf : HasFiniteSupport f)
    {t : ℂ} (ht : t ≠ 0) (h : ∀ z, f (z-t) = f z) (z : ℂ) : f z = 0 := by
  have hp : Function.Periodic f (-t) := fun z => by rw [← sub_eq_add_neg]; exact h z
  let a := fun n : ℕ => z + n • (-t)
  have hi : Injective a := by
    intro i j e
    simp only [a,nsmul_eq_mul,add_right_inj] at e
    exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (neg_ne_zero.mpr ht) e)
  by_contra hn
  apply (Set.infinite_range_of_injective hi) (hf.subset _)
  rintro _ ⟨n,rfl⟩
  exact (hp.nsmul n z).trans_ne hn

variable {p : ℂ →+ ℂ} {f : Circle → ℂ → ℂ}

private theorem drop_term (h : Projected q p m x f) (hs : Separates q p m x)
    {b i} (hb : ¬(b = false ∧ i = 0)) (y z) :
    f (prev b (q i) y) (z - p (shiftAt b (q i) y)) = f (prev b (q i) y) z := by
  by_cases he : (prev b (q i) y)^m = x^m
  · have hz : p (shiftAt b (q i) y) = 0 := by_contra fun hn =>
      hb ((hs _ _ _ he).mp hn)
    rw [hz,sub_zero]
  · rw [h.level _ he,h.level _ he]

theorem Projected.not_separated (h : Projected q p m x f) (hs : Separates q p m x) :
    False := by
  have h₁ (z : ℂ) (y) : C q true (fun v => f v z) y = 0 := by
    have e := h.step true y z
    simp_rw [drop_term h hs (b := true) (by simp)] at e
    exact e
  have h₀ (z : ℂ) := normal (h.finite_y z) (h₁ z)
  have he (y : Circle) (z : ℂ) :
      f (prev false (q 0) y) (z - p (shiftAt false (q 0) y)) = f (prev false (q 0) y) z := by
    have hz := sub_eq_zero.mpr ((h.step false y z).trans (h₀ z y).symm)
    unfold C at hz
    rw [← sum_sub_distrib, sum_eq_single (0 : Fin 3)] at hz
    · rw [← mul_sub] at hz
      have hn : coeff (q 0) ≠ 0 := by unfold coeff signTerm; split <;> simp
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
    · intro i _ hi
      rw [drop_term h hs (by simp [hi]) y z, sub_self]
    · simp
  obtain ⟨y,z,hy⟩ := h.live
  have hl : y ^ m = x ^ m := by_contra (fun hn => hy (h.level _ hn _))
  have hn := (hs false 0 y hl).mpr ⟨rfl,rfl⟩
  apply hy
  apply finite_aperiodic (h.finite_z _) hn _ z
  intro u
  simpa [shiftAt,prev] using he (y * (q 0).alignedU) u

theorem not_separated {L : Layout 7} (h : L.realizes (pack q))
    (hm : 0 < m) (h7 : ¬7 ∣ m) (hu : ∀ i, (q i).u ^ m = 1)
    (hs : ∀ x, ∃ p, Separates q p m x) : False := by
  obtain ⟨x,w,hw,hl,hx,he⟩ := of_layout h hm h7 hu
  obtain ⟨p,hp⟩ := hs x
  obtain ⟨f,hf⟩ := he.specialize hw hl hx p
  exact hf.not_separated hp

end Hepta.Mirror
