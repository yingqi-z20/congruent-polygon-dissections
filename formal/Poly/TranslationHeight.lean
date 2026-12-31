module

public import Poly.TranslationRank
public import Hepta.Lattice
public import Hepta.Endpoint

@[expose] public section

/-! Height bound for the ideal of the translation sums. We work over
the integer group ring of a finitely generated lattice. The prime p is
used only to choose a proper ideal above the translation sums. -/

noncomputable section
namespace Poly.Translation
open Hepta Hepta.Lat Finset Module

variable {L : AddSubgroup ℂ} {n p s t : ℕ} {ι : Type*} [Fintype ι]

def residue (p : ℕ) : Mass →+* ZMod p := (Int.castRingHom _).comp weight

@[simp] theorem residue_X (p : ℕ) (x : ℂ) : residue p (X x) = 1 := by
  simp [residue]

private theorem relation (P : Ideal (R L)) [P.IsPrime] (x y : L)
    (hs : (s : R L) ∉ P) (ht : t = 0 ∨ t = s)
    (h : (s : R L) * Lat.edge x y + (t : R L) * Lat.edge (-x) (-y) ∈ P) :
    mon (x - y) - 1 ∈ P ∨ mon (x + y) - 1 ∈ P := by
  have cancel {z : R L} (hz : (s:R L) * z ∈ P) : z ∈ P :=
    (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hz).resolve_left hs
  rcases ht with rfl | rfl
  · rw [Nat.cast_zero,zero_mul,add_zero] at h
    exact .inl (diff_mem P (cancel h))
  rw [← mul_add] at h
  have ha := Ideal.mul_mem_left P (mon (x+y)) (cancel h)
  have he : mon (x+y) * (Lat.edge x y + Lat.edge (-x) (-y)) =
      Lat.edge x y * (mon (x+y) - 1) := by
    rw [Lat.edge,Lat.edge,mul_add,mul_sub (mon (x+y)) (mon (-x)),mon_mul,mon_mul,
      show x+y+ -x = y by abel,show x+y+ -y = x by abel]
    ring
  rw [he] at ha
  exact (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› ha).imp_left (diff_mem P)

private theorem rank_at_prime (hn : 0 < n) (P : Ideal (R L)) [P.IsPrime]
    (x y : Fin n → L) (hx : ∀ i, (x i).val = root n ^ (i.val + 1))
    (hy : ∀ i, (y i).val = root n ^ i.val)
    (h : ∀ i, mon (x i - y i) - 1 ∈ P ∨ mon (x i + y i) - 1 ∈ P) :
    (bound n : ℕ∞) ≤ P.height := by
  classical
  let v (i : Fin n) := if mon (x i - y i) - 1 ∈ P then x i - y i else x i + y i
  have hv (i) : mon (v i) - 1 ∈ P := by
    unfold v
    split
    · assumption
    · exact (h i).resolve_left (by assumption)
  let W := Submodule.span ℚ (Set.range (fun i => (v i).val))
  have : FiniteDimensional ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hr : bound n ≤ finrank ℚ W := by
    apply signed_rank hn
    intro j hj
    let i : Fin n := ⟨j,hj⟩
    have hm : (v i).val ∈ W := Submodule.subset_span (Set.mem_range_self i)
    unfold v at hm
    split at hm
    · left; simpa only [AddSubgroup.coe_sub,hx,hy,i] using hm
    · right; simpa only [AddSubgroup.coe_add,hx,hy,i] using hm
  exact (show (bound n : ℕ∞) ≤ (finrank ℚ W : ℕ∞) by exact_mod_cast hr).trans
    (height_family P v hv)

/-- A common family of translation sums suffices. The right hand side
allows either one side or a pair of opposite parallel sides, with
multiplicity s prime to p. -/
theorem bound_of_equations (hn : 0 < n) (hp : p.Prime)
    (hs : ¬ p ∣ s) (ht : t = 0 ∨ t = s)
    (A : ι → Mass) (B : Fin n → ι → Mass)
    (ha : ∀ i, residue p (A i) = 0)
    (he : ∀ j : Fin n, ∑ i, A i * B j i =
      (s : Mass) * Hepta.edge (root n) j.val + (t : Mass) * opp (root n) j.val) :
    bound n ≤ Fintype.card ι := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let b (w : Fin n × ι) := B w.1 w.2
  let u (j : Fin n) := root n ^ (j.val+1)
  let v (j : Fin n) := root n ^ j.val
  obtain ⟨L,hfg,hL,hV⟩ := Lat.lattice (Set.range A ∪ Set.range b)
    (Set.range u ∪ Set.range v) ((Set.finite_range _).union (Set.finite_range _))
      ((Set.finite_range _).union (Set.finite_range _))
  have hA (i) : ∃ a, inc L a = A i := hL (.inl (Set.mem_range_self i))
  have hB (j i) : ∃ c, inc L c = B j i := hL (.inr (Set.mem_range_self (j,i)))
  choose a ea using hA
  choose c ec using hB
  let x (j) : L := ⟨u j,hV (.inl (Set.mem_range_self j))⟩
  let y (j) : L := ⟨v j,hV (.inr (Set.mem_range_self j))⟩
  let f := (residue p).comp (inc L)
  let S := univ.image a
  have incl : Ideal.span (S : Set (R L)) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    change residue p (inc L (a i)) = 0
    rw [ea,ha]
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have : IsNoetherianRing (R L) := Lat.noetherian hfg
  obtain ⟨P,hP,hker⟩ := Ideal.exists_minimalPrimes_le incl
  have : P.IsPrime := hP.1.1
  have hs' : (s : R L) ∉ P := by
    intro h
    have hz := RingHom.mem_ker.mp (hker h)
    rw [map_natCast] at hz
    exact hs ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hr : (bound n : ℕ∞) ≤ P.height := by
    apply rank_at_prime hn P x y (fun _ => rfl) (fun _ => rfl)
    intro j
    apply relation P _ _ hs' ht
    have ee : (s : R L) * Lat.edge (x j) (y j) + (t : R L) * Lat.edge (-(x j)) (-(y j)) =
        ∑ i, a i * c j i := by
      apply Lat.injective L
      simp only [map_add,map_mul,map_natCast,map_sum,Lat.edge,map_sub,inc_mon,
        AddSubgroup.coe_neg,ea,ec]
      exact (he j).symm
    rw [ee]
    apply Ideal.sum_mem
    intro i hi
    exact Ideal.mul_mem_right _ P (hP.1.2 (Ideal.subset_span (mem_image_of_mem a hi)))
  have hcard : bound n ≤ S.card := by
    exact_mod_cast hr.trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP)
  exact hcard.trans (card_image_le.trans_eq card_univ)

end Poly.Translation
