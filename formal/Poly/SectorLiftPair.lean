module

public import Poly.SectorLiftArea

@[expose] public section

/-!
Pairing all motions with their half turns. We prove that the partner
map is an involution, then work with one representative from each pair.
-/
noncomputable section
namespace Poly.Lift
open Set Hepta
open scoped Classical
variable {ι : Type*} {d : ℕ} {T : Template} {A : ι → Move}

private theorem moves_distinct (hd : 2 ≤ d) (ht : Tiles d T A) {j k : ι}
    (hr : (A j).turn ≡ (A k).turn [MOD 2*d]) (hf : (A j).flip = (A k).flip)
    (hs : (A j).shift = (A k).shift) : j = k := by
  have hn : 3 ≤ 2*d := by omega
  have he : action (2*d) (A j) = action (2*d) (A k) := by
    apply IsometryEquiv.ext
    intro z
    rw [action_apply,action_apply,hf,hs,pow_eq_pow_of_modEq hr
      (root_primitive (by omega : 0 < 2*d)).pow_eq_one]
  have hth : (interior (piece (2*d) T)).Nonempty := by
    have hz := sec_origin_mem hn
    rw [← ht.cover] at hz
    obtain ⟨_,z,hz,-⟩ := mem_iUnion.mp hz
    obtain ⟨K,_,hk,he⟩ := piece_region hn T
    rw [he] at hz ⊢
    obtain ⟨C,hC,-⟩ := mem_sUnion.mp hz
    exact (hk C hC).thick.mono (interior_mono (subset_sUnion_of_mem hC))
  by_contra hne
  have h := ht.apart hne
  dsimp only at h
  rw [he, ← iso_int] at h
  obtain ⟨z,hz⟩ := hth.image (action (2*d) (A k))
  exact disjoint_left.mp h hz hz

private theorem halves {r s : ℕ} (hd : 2 ≤ d) (h : s ≡ r + d [MOD 2*d]) :
    s % (2*d) < d ↔ ¬ r % (2*d) < d := by
  have hlt := Nat.mod_lt r (by omega : 0 < 2*d)
  rw [Nat.ModEq, ← Nat.mod_add_mod] at h
  rw [h]
  by_cases hr : r % (2*d) < d
  · rw [Nat.mod_eq_of_lt (by omega : r % (2*d) + d < 2*d)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : r % (2*d) + d ≥ 2*d),
      Nat.mod_eq_of_lt (by omega : r % (2*d) + d - 2*d < 2*d)]
    omega

private def firstHalf (d : ℕ) (A : ι → Move) (j : ι) := (A j).turn % (2*d) < d

private theorem pair_sum [Fintype ι] {π : ι → ι} (hπ : Function.Involutive π)
    (hr : ∀ j, firstHalf d A (π j) ↔ ¬ firstHalf d A j)
    {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ j, f j = ∑ j ∈ Finset.univ.filter (firstHalf d A), (f j + f (π j)) := by
  have he :
      ∑ j ∈ Finset.univ.filter (firstHalf d A), f (π j) =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ firstHalf d A j), f j := by
    apply Finset.sum_bij' (fun j _ => π j) (fun j _ => π j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
        (hr j).mp h (Finset.mem_filter.mp hj).2⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr j).mpr (Finset.mem_filter.mp hj).2⟩
    · exact fun _ _ => hπ _
    · exact fun _ _ => hπ _
    · exact fun _ _ => rfl
  rw [Finset.sum_add_distrib, he, Finset.sum_filter_add_sum_filter_not]

private theorem two_residues (hd : 2 ≤ d) {r s : ℕ} (h : s ≡ r + d [MOD 2*d])
    (t : ℕ) (w : ℝ) :
    (if r ≡ t [MOD 2*d] then w else 0) + (if s ≡ t [MOD 2*d] then w else 0) =
    (if r ≡ t [MOD d] then w else 0) := by
  have hr : s ≡ r [MOD d] := Nat.modEq_add_modulus_iff.mp (h.of_mul_left 2)
  by_cases he : r ≡ t [MOD 2*d]
  · have hn : ¬ s ≡ t [MOD 2*d] := by
      intro ht
      have h' := h.symm.trans (ht.trans he.symm)
      have h₀ := Nat.add_modEq_left_iff.mp h'
      have := Nat.le_of_dvd (by omega : 0 < d) h₀
      omega
    rw [ite_eq_left he,ite_eq_right hn,ite_eq_left (he.of_mul_left 2),add_zero]
  rw [ite_eq_right he,zero_add]
  by_cases he' : r ≡ t [MOD d]
  · obtain ⟨b,hb,_⟩ := unique_layer (by omega : 0 < d) (by decide : 0 < 2) he'
    rw [mul_comm d 2] at hb
    have hs : s ≡ t [MOD 2*d] := by
      fin_cases b
      · simp only [mul_zero,add_zero] at hb
        exact (he hb).elim
      · exact h.trans (by simpa using hb)
    rw [ite_eq_left hs,ite_eq_left he']
  · have hn : ¬ s ≡ t [MOD 2*d] := fun hh => he' (hr.symm.trans (hh.of_mul_left _))
    rw [ite_eq_right hn,ite_eq_right he']

/-- Slot in the quotient by the half turn. The first sign has disappeared. -/
def position (m : Move) (b : Bool) : ℕ := m.turn + if m.flip = b then 1 else 0

def classArea (d : ℕ) (T : Template) (b : Bool) : ℝ :=
  labelArea d T (true,b) + labelArea d T (false,b)

private theorem slot_quotient (d : ℕ) (m : Move) (l : Label) :
    slot d m l ≡ position m l.2 [MOD d] := by
  apply Nat.ModEq.add_left
  split
  · exact Nat.add_modEq_left
  · rw [zero_add]

private theorem paired_contribution (hd : 2 ≤ d) (T : Template) {m m' : Move}
    (hr : m'.turn ≡ m.turn + d [MOD 2*d]) (hf : m'.flip = m.flip) (s : ℕ) :
    (∑ l : Label, if slot d m l ≡ s [MOD 2*d] then labelArea d T l else 0) +
    (∑ l : Label, if slot d m' l ≡ s [MOD 2*d] then labelArea d T l else 0) =
    ∑ b : Bool, if position m b ≡ s [MOD d] then classArea d T b else 0 := by
  have he (l : Label) :
      (if slot d m l ≡ s [MOD 2*d] then labelArea d T l else 0) +
      (if slot d m' l ≡ s [MOD 2*d] then labelArea d T l else 0) =
      (if position m l.2 ≡ s [MOD d] then labelArea d T l else 0) := by
    have h : slot d m' l ≡ slot d m l + d [MOD 2*d] := by
      simp only [slot,hf]
      rw [add_right_comm m.turn]
      exact hr.add_right _
    have hi : slot d m l ≡ s [MOD d] ↔ position m l.2 ≡ s [MOD d] :=
      ⟨fun g => (slot_quotient d m l).symm.trans g, fun g => (slot_quotient d m l).trans g⟩
    rw [two_residues hd h]
    simp only [hi]
  rw [← Finset.sum_add_distrib]
  simp_rw [he]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_bool, classArea]
  by_cases h : position m b ≡ s [MOD d] <;> simp [h]

theorem paired_area [Fintype ι] (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (hp : Paired d A) :
    ∃ (B : Finset ι) (C : ℝ), Fintype.card ι = 2*B.card ∧ 0 < C ∧
      ∀ s : ℕ, C = ∑ j ∈ B, ∑ b : Bool,
        if position (A j) b ≡ s [MOD d] then classArea d T b else 0 := by
  choose π hr hf hs using hp
  have hinv : Function.Involutive π := by
    intro j
    refine moves_distinct hd ht ?_ ((hf (π j)).trans (hf j)) ((hs (π j)).trans (hs j))
    have h := (hr (π j)).trans ((hr j).add_right d)
    rw [show (A j).turn + d + d = (A j).turn + 2*d by omega] at h
    exact Nat.modEq_add_modulus_iff.mp h
  have hb (j) : firstHalf d A (π j) ↔ ¬ firstHalf d A j := halves hd (hr j)
  obtain ⟨C,hC,h⟩ := area_balance hd hl ht
  refine ⟨Finset.univ.filter (firstHalf d A),C,?_,hC,?_⟩
  · simpa [mul_comm] using pair_sum hinv hb (fun _ => (1 : ℕ))
  · intro s
    rw [h, pair_sum hinv hb]
    exact Finset.sum_congr rfl fun j _ => paired_contribution hd T (hr j) (hf j) s

end Poly.Lift
