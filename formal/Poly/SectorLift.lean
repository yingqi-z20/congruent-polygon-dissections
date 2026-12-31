module

public import Poly.SectorLiftCriterion

@[expose] public section

/-!
Sector lifting. Replacing each move by its copies one old turn apart
gives a dissection for all positive odd factors. For even factors the
criterion is equality of the negative-label coverage in opposite sectors.
-/
noncomputable section
namespace Poly.Lift
open Set Hepta
variable {ι : Type*} {d a : ℕ} {T : Template} {A : ι → Move}

/-- Repeat every whole motion, keeping translation and reflection unchanged. -/
def lifted (d a : ℕ) (A : ι → Move) (q : ι × Fin a) : Move :=
  { A q.1 with turn := (A q.1).turn + 2*d*q.2.val }

theorem Legal.lifted_moves (ha : Legal T A) (d a : ℕ) : Legal T (lifted d a A) :=
  fun q => ha q.1

theorem clean_lifted (ha : 0 < a) {p : Point} :
    Clean T (lifted d a A) p ↔ Clean T A p :=
  ⟨fun h j => h (j,⟨0,ha⟩), fun h q => h q.1⟩

/-- Every residue in the larger cycle projecting to x is represented
by a unique copy number. -/
theorem unique_layer {x y n : ℕ} (hn : 0 < n) (ha : 0 < a)
    (h : x ≡ y [MOD n]) : ∃! b : Fin a, x + n*b.val ≡ y [MOD n*a] := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp h
  have ha' : 0 < (a:ℤ) := by exact_mod_cast ha
  have h0 := Int.emod_nonneg k ha'.ne'
  let b : Fin a := ⟨(k % (a:ℤ)).toNat, (Int.toNat_lt h0).mpr (Int.emod_lt_of_pos k ha')⟩
  have hb : x + n*b.val ≡ y [MOD n*a] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨k / (a:ℤ), ?_⟩
    push_cast
    rw [show (b.val : ℤ) = k % a from Int.toNat_of_nonneg h0, ← sub_sub,
      hk, ← mul_sub, mul_assoc, sub_eq_iff_eq_add.mpr
        (by rw [add_comm]; exact (Int.emod_add_mul_ediv k (a:ℤ)).symm)]
  exact ⟨b,hb,fun c hc => Fin.ext ((Nat.ModEq.mul_left_cancel' hn.ne'
    (Nat.ModEq.add_left_cancel' x (hc.trans hb.symm))).eq_of_lt_of_lt c.isLt b.isLt)⟩

private def Reduced (d a : ℕ) (T : Template) (A : ι → Move)
    (s : ℕ) (p : Point) (q : ι × Label) : Prop :=
  slot (d*a) (A q.1) q.2 ≡ s [MOD 2*d] ∧ p ∈ patch T (A q.1) q.2

private theorem layer_hit {s : ℕ} {p : Point} (j : ι) (b : Fin a) (l : Label) :
    Hit (d*a) T (lifted d a A) s p ((j,b),l) ↔
      (slot (d*a) (A j) l + 2*d*b.val ≡ s [MOD 2*d*a]) ∧ p ∈ patch T (A j) l := by
  have he : slot (d*a) (lifted d a A (j,b)) l = slot (d*a) (A j) l + 2*d*b.val := by
    simp only [slot, lifted]
    exact add_right_comm ..
  unfold Hit
  exact and_congr_left' (by dsimp only; rw [he, mul_assoc 2 d a])

private theorem layer_iff (hd : 2 ≤ d) (ha : 0 < a) (s : ℕ) (p : Point) :
    (∃! q, Hit (d*a) T (lifted d a A) s p q) ↔ ∃! q, Reduced d a T A s p q := by
  let drop : ((ι × Fin a) × Label) → ι × Label := fun q => (q.1.1,q.2)
  have down (q) (hq : Hit (d*a) T (lifted d a A) s p q) : Reduced d a T A s p (drop q) := by
    rcases q with ⟨⟨j,b⟩,l⟩
    obtain ⟨hc,hp⟩ := (layer_hit j b l).mp hq
    exact ⟨Nat.add_modulus_mul_modEq_iff.mp (hc.of_mul_right a),hp⟩
  have up (q) (hq : Reduced d a T A s p q) :
      ∃! q', Hit (d*a) T (lifted d a A) s p q' ∧ drop q' = q := by
    rcases q with ⟨j,l⟩
    obtain ⟨b,hb,hu⟩ := unique_layer (by omega : 0 < 2*d) ha hq.1
    refine ⟨((j,b),l), ⟨(layer_hit j b l).mpr ⟨hb,hq.2⟩,rfl⟩, ?_⟩
    rintro ⟨⟨j',b'⟩,l'⟩ ⟨h',he⟩
    change (j',l') = (j,l) at he
    cases he
    rw [hu b' ((layer_hit _ _ _).mp h').1]
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h.exists
    refine ⟨drop q,down q hq, ?_⟩
    intro u hu
    obtain ⟨q',hq',he⟩ := (up u hu).exists
    exact he.symm.trans (congrArg drop (h.unique hq' hq))
  · rintro ⟨u,hu,hunique⟩
    obtain ⟨q,hq,hunique'⟩ := up u hu
    exact ⟨q,hq.1,fun q' h' => hunique' q' ⟨h',hunique _ (down q' h')⟩⟩

private theorem lifted_iff_reduced [Finite ι] (hd : 2 ≤ d) (ha : 0 < a) (hl : Legal T A) :
    Tiles (d*a) T (lifted d a A) ↔
      ∀ s p, p ∈ interior triangle → Clean T A p → ∃! q, Reduced d a T A s p q := by
  have hda : 2 ≤ d*a := hd.trans (Nat.le_mul_of_pos_right _ ha)
  rw [tiles_iff hda (hl.lifted_moves d a), Balanced]
  simp only [clean_lifted ha, layer_iff hd ha]

private theorem slot_odd (d : ℕ) (ho : Odd a) (m : Move) (l : Label) :
    slot (d*a) m l ≡ slot d m l [MOD 2*d] := by
  apply Nat.ModEq.add_left
  apply Nat.ModEq.add_right
  split
  · obtain ⟨k,rfl⟩ := ho
    rw [show d*(2*k+1) = d + 2*d*k by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
  · exact .rfl

/-- Odd factors preserve every slot modulo the old number of sectors. -/
theorem odd_lift_iff [Finite ι] (hd : 2 ≤ d) (ha : 0 < a) (hl : Legal T A) (ho : Odd a) :
    Tiles (d*a) T (lifted d a A) ↔ Tiles d T A := by
  rw [lifted_iff_reduced hd ha hl, tiles_iff hd hl]
  have he (s p q) : Reduced d a T A s p q ↔ Hit d T A s p q := by
    have h := slot_odd d ho (A q.1) q.2
    exact and_congr_left' ⟨fun g => h.symm.trans g, fun g => h.trans g⟩
  simp only [he, Balanced]

/-- Coverage by a negative label. At clean interior points of a valid
base tiling this represents multiplicity one, otherwise zero. -/
def Negative (d : ℕ) (T : Template) (A : ι → Move) (s : ℕ) (p : Point) : Prop :=
  ∃ q : ι × Label, q.2.1 = true ∧ Hit d T A s p q

def Opposite (d : ℕ) (T : Template) (A : ι → Move) : Prop :=
  ∀ s p, p ∈ interior triangle → Clean T A p →
    (Negative d T A s p ↔ Negative d T A (s+d) p)

private theorem reduced_even (he : Even a) (s : ℕ) (p : Point) (q : ι × Label) :
    Reduced d a T A s p q ↔
      (if q.2.1 then Hit d T A (s+d) p q else Hit d T A s p q) := by
  split
  · rename_i h
    have hm : slot (d*a) (A q.1) q.2 + d ≡ slot d (A q.1) q.2 [MOD 2*d] := by
      obtain ⟨k,rfl⟩ := he
      simp only [slot,h,ite_true]
      rw [show d * (k+k) = 2*d*k by ring,
        show ∀ x y : ℕ, x + (2*d*k + y) + d = x + (d+y) + 2*d*k by intros; omega]
      exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
    exact and_congr_left' ⟨fun g => hm.symm.trans (g.add_right d),
      fun g => Nat.ModEq.add_right_cancel' d (hm.trans g)⟩
  · rename_i h
    simp only [Reduced, Hit, slot, ite_eq_right h]

private theorem mix_iff {α : Type*} {P Q : α → Prop} (f : α → Bool)
    (hp : ∃! x, P x) (hq : ∃! x, Q x) :
    (∃! x, if f x then Q x else P x) ↔ ((∃ x, f x = true ∧ P x) ↔ ∃ x, f x = true ∧ Q x) := by
  constructor
  · intro h
    constructor
    · rintro ⟨x,hf,hx⟩
      obtain ⟨y,hy⟩ := h.exists
      split at hy
      · exact ⟨y,by assumption,hy⟩
      · rename_i hfy
        exact (hfy ((hp.unique hy hx).symm ▸ hf)).elim
    · rintro ⟨y,hf,hy⟩
      obtain ⟨x,hx⟩ := hp.exists
      refine ⟨x,?_,hx⟩
      by_contra hfx
      have hxy := h.unique (y₁ := x) (y₂ := y) (by rw [ite_eq_right hfx]; exact hx)
        (by rw [ite_eq_left hf]; exact hy)
      exact hfx (hxy.symm ▸ hf)
  · intro h
    by_cases h' : ∃ x, f x = true ∧ P x
    · obtain ⟨x,hf,hx⟩ := h'
      obtain ⟨y,hfy,hy⟩ := h.mp ⟨x,hf,hx⟩
      refine ⟨y,by simpa only [ite_eq_left hfy] using hy,?_⟩
      intro z hz
      split at hz
      · exact hq.unique hz hy
      · rename_i hfz
        exact (hfz ((hp.unique hz hx).symm ▸ hf)).elim
    · obtain ⟨x,hx⟩ := hp.exists
      have hf : f x ≠ true := fun he => h' ⟨x,he,hx⟩
      refine ⟨x,by simpa only [ite_eq_right hf] using hx,?_⟩
      intro z hz
      split at hz
      · exact (h' (h.mpr ⟨z,by assumption,hz⟩)).elim
      · exact hp.unique hz hx

theorem even_lift_iff [Finite ι] (hd : 2 ≤ d) (ha : 0 < a) (hl : Legal T A)
    (ht : Tiles d T A) (he : Even a) :
    Tiles (d*a) T (lifted d a A) ↔ Opposite d T A := by
  have hb := balanced_of_tiles hd hl ht
  rw [lifted_iff_reduced hd ha hl, Opposite]
  refine forall_congr' fun s => forall_congr' fun p =>
    imp_congr_right fun hp => imp_congr_right fun hc => ?_
  simp only [reduced_even he]
  exact mix_iff (fun q : ι × Label => q.2.1) (hb s p hp hc) (hb (s+d) p hp hc)

/-- Closure of the action table under a half turn. -/
def Paired (d : ℕ) (A : ι → Move) : Prop :=
  ∀ i, ∃ j, (A j).turn ≡ (A i).turn + d [MOD 2*d] ∧
    (A j).flip = (A i).flip ∧ (A j).shift = (A i).shift

theorem Negative.next (hpair : Paired d A) {s : ℕ} {p : Point}
    (h : Negative d T A s p) : Negative d T A (s+d) p := by
  obtain ⟨⟨j,l⟩,hneg,hs,hp⟩ := h
  obtain ⟨k,ht,hf,hv⟩ := hpair j
  refine ⟨(k,l),hneg,?_,?_⟩
  · apply Nat.ModEq.trans _ (hs.add_right d)
    simp only [slot,hf]
    rw [add_right_comm (A j).turn]
    exact ht.add_right _
  · simpa only [patch, coords, offset, hf, hv] using hp

theorem Paired.opposite (hpair : Paired d A) (T : Template) : Opposite d T A := by
  intro s p _ _
  refine ⟨Negative.next hpair, fun h => ?_⟩
  obtain ⟨q,hq,hs,hp⟩ := h.next hpair
  rw [show s + d + d = s + 2*d by omega, Nat.modEq_add_modulus_iff] at hs
  exact ⟨q,hq,hs,hp⟩

/-- The refinement is necessary and sufficient for this specific lift.
For even factors it suffices to check the double. -/
theorem lift_iff [Finite ι] (hd : 2 ≤ d) (ha : 0 < a) (hl : Legal T A)
    (ht : Tiles d T A) :
    Tiles (d*a) T (lifted d a A) ↔ Odd a ∨ Opposite d T A := by
  rcases Nat.even_or_odd a with he | ho
  · rw [even_lift_iff hd ha hl ht he, or_iff_right (Nat.not_odd_iff_even.mpr he)]
  · exact iff_of_true ((odd_lift_iff hd ha hl ho).mpr ht) (Or.inl ho)

theorem lift_iff_double [Finite ι] (hd : 2 ≤ d) (ha : 0 < a) (hl : Legal T A)
    (ht : Tiles d T A) (he : Even a) :
    Tiles (d*a) T (lifted d a A) ↔ Tiles (d*2) T (lifted d 2 A) := by
  rw [even_lift_iff hd ha hl ht he, even_lift_iff hd (by decide : 0 < 2) hl ht even_two]

theorem lift_tiles [Finite ι] (hd : 2 ≤ d) (ha : 0 < a) (hl : Legal T A)
    (ht : Tiles d T A) (h : Odd a ∨ Paired d A) : Tiles (d*a) T (lifted d a A) :=
  (lift_iff hd ha hl ht).mpr (h.imp_right fun hp => hp.opposite T)

/-- The sector lifting criterion for arbitrary finite unions, with
arbitrary real translation lengths. -/
theorem lift_splits [Fintype ι] (hd : 2 ≤ d) (ha : 0 < a) (hl : Legal T A)
    (ht : Tiles d T A) (h : Odd a ∨ Paired d A) :
    Splits (2*d*a) (Fintype.card ι*a) := by
  have hda : 2 ≤ d*a := hd.trans (Nat.le_mul_of_pos_right _ ha)
  simpa only [Fintype.card_prod, Fintype.card_fin, mul_assoc] using
    (lift_tiles hd ha hl ht h).splits hda

end Poly.Lift
