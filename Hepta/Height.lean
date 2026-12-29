module
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section
noncomputable section
namespace Hepta.Height
open Function Ideal

/-! Two elementary height inequalities. The polynomial ring used later is
only a carrier for a finitely generated subalgebra. No local ring is needed. -/
variable {R S : Type*} [CommRing R] [CommRing S]

theorem step {I J : Ideal R} [I.IsPrime] [J.IsPrime] {n : ℕ} (h : I < J)
    (hi : n ≤ I.height) : (↑(n+1) : ℕ∞) ≤ J.height := by
  rw [Nat.cast_add,Nat.cast_one]
  exact le_trans (add_le_add_left hi _) (height_add_one_le_of_lt_of_isPrime h)

theorem chain {n : ℕ} (P : ℕ → Ideal R) (hp : ∀ i, (P i).IsPrime)
    (hs : ∀ i < n, P i < P (i+1)) : (n:ℕ∞) ≤ (P n).height := by
  induction n with
  | zero => simp
  | succ k ih =>
    have := hp k
    have := hp (k+1)
    exact step (hs k k.lt_succ_self) (ih (fun i h => hs i (by omega)))

theorem comap_strict {f : R →+* S} (hf : Surjective f) {p q : Ideal S} (h : p < q) :
    p.comap f < q.comap f :=
  lt_of_le_not_ge (comap_mono h.le)
    (fun e => h.not_ge ((comap_le_comap_iff_of_surjective f hf q p).mp e))

theorem comap_lower {f : R →+* S} (hf : Surjective f) {p : Ideal S} [p.IsPrime]
    {d : ℕ} (hd : ∀ q : Ideal R, q.IsPrime → RingHom.ker f ≤ q → q ≤ p.comap f → d ≤ q.height)
    {n : ℕ} (hn : n ≤ p.height) : (↑(d+n) : ℕ∞) ≤ (p.comap f).height := by
  induction n generalizing p with
  | zero => simpa using hd _ (comap_isPrime p f) (ker_le_comap f) le_rfl
  | succ n ih =>
    have hnot : ¬p.height ≤ n := by
      intro h
      have he := hn.trans h
      exact (Nat.not_succ_le_self n) (by exact_mod_cast he)
    rw [height_le_iff] at hnot
    push Not at hnot
    obtain ⟨q,hq,hle,hge⟩ := hnot
    have hlt := comap_strict hf hle
    rw [← Nat.add_assoc]
    exact step hlt (ih (p := q) (fun z hz hk he => hd z hz hk (he.trans hlt.le)) hge)

theorem comap_height [IsNoetherianRing S] {f : R →+* S} (hf : Surjective f)
    {p : Ideal S} [p.IsPrime] {d : ℕ}
    (hd : ∀ q : Ideal R, q.IsPrime → RingHom.ker f ≤ q → q ≤ p.comap f → d ≤ q.height) :
    d + p.height ≤ (p.comap f).height := by
  have he := ENat.natCast_toNat (height_ne_top_of_isPrime (I := p))
  have hu := comap_lower hf hd he.le
  rw [Nat.cast_add,he] at hu
  exact hu


/-- Impose finitely many equations in an augmented algebra. If all
variables then become constants, the height of any constraints thus
forced in the base ring must fit in the remaining number of equations. -/
theorem bound [IsNoetherianRing R] [IsNoetherianRing S]
    (ε : S →+* R) (ι : R →+* S) (hi : LeftInverse ε ι)
    (m : Ideal R) [m.IsPrime] {r d : ℕ} (hr : (r:ℕ∞) ≤ (RingHom.ker ε).height)
    {J : Type*} [Fintype J] (x : J → S) (hx : ∀ j, ε (x j) ∈ m)
    (hs : Surjective ((Ideal.Quotient.mk (Ideal.span (Set.range x))).comp ι))
    (hd : ∀ q : Ideal R, q.IsPrime → q ≤ m →
      (∀ z, ι z ∈ Ideal.span (Set.range x) → z ∈ q) → d ≤ q.height) :
    r + d ≤ Fintype.card J := by
  let M := m.comap ε
  let B := Ideal.span (Set.range x)
  have hsub : Set.range x ⊆ M := by
    rintro _ ⟨i,rfl⟩
    exact hx i
  have hle : B ≤ M := Ideal.span_le.mpr hsub
  let π := Ideal.Quotient.mk B
  let N := M.map π
  have hk : RingHom.ker π ≤ M := by
    unfold π
    rw [Ideal.mk_ker]
    exact hle
  have hp : N.IsPrime := Ideal.map_isPrime_of_surjective (show Surjective π from Ideal.Quotient.mk_surjective) hk
  have hc : N.comap (π.comp ι) = m := by
    have hN : N.comap π = M := by
      unfold N
      rw [Ideal.comap_map_of_surjective π (show Surjective π from Ideal.Quotient.mk_surjective)]
      exact sup_eq_left.mpr hk
    rw [← Ideal.comap_comap,hN]
    ext a
    change ε (ι a) ∈ m ↔ a ∈ m
    rw [hi a]
  have hl : r + m.height ≤ M.height :=
    comap_height hi.surjective (fun _ _ he _ => hr.trans (height_mono he))
  have hu := Ideal.height_le_height_add_encard_of_subset (p := M) _ hsub
  have : IsNoetherianRing (S ⧸ B) := isNoetherianRing_of_surjective S _ π Ideal.Quotient.mk_surjective
  have hl' : d + N.height ≤ (N.comap (π.comp ι)).height := by
    apply comap_height hs
    intro q hq he hle
    rw [hc] at hle
    exact hd q hq hle fun z hz => he (RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hz))
  rw [hc] at hl'
  have hj : (Set.range x).encard ≤ Fintype.card J := by
    simpa using (Set.encard_image_le (s := Set.univ) (f := x))
  have h : ↑(r+d) + N.height ≤ ↑(Fintype.card J) + N.height := by
    rw [Nat.cast_add,add_assoc,add_comm (↑(Fintype.card J) : ℕ∞)]
    exact (add_le_add_right hl' _).trans (hl.trans (hu.trans (add_le_add_right hj _)))
  exact_mod_cast (ENat.add_le_add_iff_right (height_ne_top_of_isPrime (I := N))).mp h

end Hepta.Height
