module

public import Existence.Arith.SZ
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Init

/-! # Sorted record lists

A record identity `∑ r, amt r * Φ (key r) = 0` is certified by a list of
record identifiers sorted by a composite code.  The checker `run` walks the
list once: every entry must decode, the composite codes must increase
strictly, and whenever the key changes the running sum must vanish.  The
final running sum is compared with an expected value.

Long lists are cut into chunks.  Each chunk is checked separately, from a
literal input state to a literal output state, and the telescoped identities
are added afterwards.  Only the decoder `f` is trusted to describe the
records; nothing about the composite code is needed for soundness. -/

@[expose] public section

namespace Existence.Records

/-- Composite sorting code of an entry: key code first, the entry itself second. -/
@[inline] def comp (code r : Nat) : Nat := Nat.add (Nat.mul code 16777216) r

/-- One pass over a list of entries.  The state is
(last composite, last key, running sum). -/
def run {κ : Type} (eq : κ → κ → Bool) (f : Nat → Option (κ × Nat × SZ)) :
    List Nat → Nat → κ → SZ → Option (Nat × κ × SZ)
  | [], c, k, s => some (c, k, s)
  | r :: rs, c, k, s =>
    match f r with
    | none => none
    | some (k', code, a) =>
      if Nat.blt c (comp code r) && (eq k' k || SZ.isZero s) then
        run eq f rs (comp code r) k' (SZ.add s a)
      else none

/-- A checked chunk: running from one literal state reaches a state equal in
value to the next literal state. -/
def check {κ : Type} (eq : κ → κ → Bool) (f : Nat → Option (κ × Nat × SZ))
    (L : List Nat) (c : Nat) (k : κ) (s : SZ) (c' : Nat) (k' : κ) (s' : SZ) : Bool :=
  match run eq f L c k s with
  | none => false
  | some (c2, k2, s2) => Nat.beq c2 c' && eq k2 k' && SZ.beq s2 s'

/-- Unpack `n` entries of `w` bits each (lowest first) from one big literal. -/
def unpack (w : Nat) (mask : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => Nat.land x mask :: unpack w mask n (Nat.shiftRight x w)

@[simp] theorem unpack_length (w mask : Nat) : ∀ (n x : Nat), (unpack w mask n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [unpack, unpack_length w mask n]

section Sound
variable {κ : Type} {eq : κ → κ → Bool} {f : Nat → Option (κ × Nat × SZ)}

/-- Composite code of a decoded entry (zero if the entry does not decode). -/
def cmp (f : Nat → Option (κ × Nat × SZ)) (r : Nat) : Nat :=
  match f r with
  | none => 0
  | some (_, code, _) => comp code r

/-- Contribution of an entry for a given key valuation. -/
def contrib (f : Nat → Option (κ × Nat × SZ)) (Φ : κ → ℤ) (r : Nat) : ℤ :=
  match f r with
  | none => 0
  | some (k, _, a) => a.val * Φ k

/-- What a successful pass guarantees. -/
structure Good (f : Nat → Option (κ × Nat × SZ)) (Φ : κ → ℤ) (L : List Nat)
    (c : Nat) (sk : ℤ) (c' : Nat) (sk' : ℤ) : Prop where
  some : ∀ r ∈ L, (f r).isSome
  lower : ∀ r ∈ L, c < cmp f r
  upper : ∀ r ∈ L, cmp f r ≤ c'
  mono : c ≤ c'
  sorted : L.Pairwise (fun a b => cmp f a < cmp f b)
  sum : sk + (L.map (contrib f Φ)).sum = sk'

theorem run_good (Φ : κ → ℤ) (hΦ : ∀ a b, eq a b = true → Φ a = Φ b) :
    ∀ (L : List Nat) (c : Nat) (k : κ) (s : SZ) (c' : Nat) (k' : κ) (s' : SZ),
      run eq f L c k s = some (c', k', s') →
      Good f Φ L c (s.val * Φ k) c' (s'.val * Φ k')
  | [], c, k, s, c', k', s', h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, by simp, by simp, le_rfl, List.Pairwise.nil, by simp⟩
  | r :: rs, c, k, s, c', k', s', h => by
    simp only [run] at h
    split at h
    · exact absurd h (by simp)
    · rename_i k1 code a hf
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hc
        obtain ⟨hlt, hk⟩ := hc
        have ih := run_good Φ hΦ rs _ _ _ _ _ _ h
        have hcr : cmp f r = comp code r := by simp [cmp, hf]
        have hcont : contrib f Φ r = a.val * Φ k1 := by simp [contrib, hf]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [hf]
          · exact ih.some x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [hcr]; exact hlt
          · exact lt_trans hlt (ih.lower x hx)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [hcr]; exact ih.mono
          · exact ih.upper x hx
        · exact le_trans (le_of_lt hlt) ih.mono
        · refine List.Pairwise.cons ?_ ih.sorted
          intro x hx
          rw [hcr]; exact ih.lower x hx
        · rw [List.map_cons, List.sum_cons, hcont, ← ih.sum, SZ.val_add]
          rcases hk with hk | hk
          · rw [hΦ _ _ hk]; ring
          · rw [(SZ.isZero_iff s).mp hk]; ring
      · exact absurd h (by simp)

theorem check_good (Φ : κ → ℤ) (hΦ : ∀ a b, eq a b = true → Φ a = Φ b)
    {L : List Nat} {c : Nat} {k : κ} {s : SZ} {c' : Nat} {k' : κ} {s' : SZ}
    (h : check eq f L c k s c' k' s' = true) :
    Good f Φ L c (s.val * Φ k) c' (s'.val * Φ k') := by
  unfold check at h
  split at h
  · exact absurd h (by simp)
  · rename_i c2 k2 s2 hr
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨rfl, hk⟩, hs⟩ := h
    have := run_good Φ hΦ L c k s c2 k2 s2 hr
    rwa [← hΦ _ _ hk, ← (SZ.beq_iff s2 s').mp hs]

theorem Good.append {L L' : List Nat} {c c' c'' : Nat} {a b d : ℤ}
    (h : Good f Φ L c a c' b) (h' : Good f Φ L' c' b c'' d) :
    Good f Φ (L ++ L') c a c'' d := by
  refine ⟨?_, ?_, ?_, le_trans h.mono h'.mono, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.some x hx
    · exact h'.some x hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.lower x hx
    · exact lt_of_le_of_lt h.mono (h'.lower x hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact le_trans (h.upper x hx) h'.mono
    · exact h'.upper x hx
  · refine List.pairwise_append.mpr ⟨h.sorted, h'.sorted, ?_⟩
    intro x hx y hy
    exact lt_of_le_of_lt (h.upper x hx) (h'.lower y hy)
  · rw [List.map_append, List.sum_append, ← add_assoc, h.sum, h'.sum]

/-- A chain of checked chunks: each chunk carries its output state, the
input state of each chunk is the output state of the previous one. -/
def Chain (eq : κ → κ → Bool) (f : Nat → Option (κ × Nat × SZ)) :
    (Nat × κ × SZ) → List (List Nat × (Nat × κ × SZ)) → Prop
  | _, [] => True
  | st, (L, st') :: rest =>
    check eq f L st.1 st.2.1 st.2.2 st'.1 st'.2.1 st'.2.2 = true ∧ Chain eq f st' rest

/-- Final state of a chain. -/
def last {α : Type} : α → List (List Nat × α) → α
  | st, [] => st
  | _, (_, st') :: rest => last st' rest

theorem chain_good (Φ : κ → ℤ) (hΦ : ∀ a b, eq a b = true → Φ a = Φ b) :
    ∀ (st : Nat × κ × SZ) (segs : List (List Nat × (Nat × κ × SZ))),
      Chain eq f st segs →
      Good f Φ (segs.map Prod.fst).flatten st.1 (st.2.2.val * Φ st.2.1)
        (last st segs).1 ((last st segs).2.2.val * Φ (last st segs).2.1)
  | st, [], _ => ⟨by simp, by simp, by simp, le_rfl, List.Pairwise.nil, by simp [last]⟩
  | st, (L, st') :: rest, ⟨h, hr⟩ => by
    have h1 := check_good Φ hΦ h
    have h2 := chain_good Φ hΦ st' rest hr
    simp only [List.map_cons, List.flatten_cons, last]
    exact h1.append h2

end Sound

/-- A list without repetitions inside a finset, at least as long as the finset,
enumerates the finset. -/
theorem sum_finset_eq_list {α : Type} [DecidableEq α] {L : List α} {R : Finset α}
    (hn : L.Nodup) (hs : ∀ r ∈ L, r ∈ R) (hc : R.card ≤ L.length) (F : α → ℤ) :
    ∑ r ∈ R, F r = (L.map F).sum := by
  have hsub : L.toFinset ⊆ R := fun r hr => hs r (List.mem_toFinset.mp hr)
  have hcard : R.card ≤ L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hn]; exact hc
  have heq : L.toFinset = R := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq, List.sum_toFinset F hn]

theorem Good.nodup {κ : Type} {f : Nat → Option (κ × Nat × SZ)} {Φ : κ → ℤ}
    {L : List Nat} {c c' : Nat} {a b : ℤ} (h : Good f Φ L c a c' b) : L.Nodup := by
  refine List.Pairwise.imp ?_ h.sorted
  intro x y hxy hxe
  subst hxe
  exact lt_irrefl _ hxy

end Existence.Records
