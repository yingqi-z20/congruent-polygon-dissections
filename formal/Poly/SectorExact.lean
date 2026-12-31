module

public import Poly.SectorState

@[expose] public section

/-!
# A one-sided certificate for finite exact-cover contradictions

Each variable is a bit position. A repeated variable in any row is
forbidden. After a choice we discard all rows it covers and forbid
every other entry in those rows. The first empty or forced row is
preferred. This preference is only a heuristic and is not used by the
proof. The search has a structural bound given by the number of rows.
-/

namespace Poly.Lift.Restrict
namespace Exact

def key (v : Var) : ℕ :=
  8 * Nat.pair v.1 v.2.1 + 4 * v.2.2.1.toNat + 2 * v.2.2.2.1.toNat + v.2.2.2.2.toNat

structure Row where
  bits : ℕ
  repeated : ℕ
  options : List ℕ

def pack : List Var → Row
  | [] => ⟨0,0,[]⟩
  | v :: vs =>
    let r := pack vs
    let i := key v
    let bit := 1 <<< i
    ⟨r.bits ||| bit, r.repeated ||| (r.bits &&& bit), i :: r.options⟩

def invalid : List Row → ℕ
  | [] => 0
  | r :: rs => r.repeated ||| invalid rs

def conflicts (i : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs =>
    if r.bits.testBit i then r.bits ||| conflicts i rs else conflicts i rs

def prefer (bad : ℕ) (r : Row) : Bool :=
  let m := r.bits - (r.bits &&& bad)
  (m &&& (m-1)) == 0

def select (bad : ℕ) : List Row → List ℕ
  | [] => []
  | r :: rs => if prefer bad r || rs.isEmpty then r.options else select bad rs

def solve : ℕ → ℕ → List Row → Bool
  | 0, _, _ => true
  | n+1, bad, rows =>
    if rows.isEmpty then true else
      (select bad rows).any fun i => !(bad.testBit i) &&
        solve n (bad ||| conflicts i rows) (rows.filter fun r => !(r.bits.testBit i))

end Exact

def feasible (constraints : List (List Var)) : Bool :=
  let rows := constraints.map Exact.pack
  Exact.solve constraints.length (Exact.invalid rows) rows

namespace Exact

private theorem key_inj : Function.Injective key := by
  rintro ⟨x,y,a,b,c⟩ ⟨x',y',a',b',c'⟩ he
  dsimp only [key] at he
  have h (u v : Bool) : u.toNat = v.toNat → u = v := by decide +revert
  have ha := Bool.toNat_le a
  have hb := Bool.toNat_le b
  have hc := Bool.toNat_le c
  have ha' := Bool.toNat_le a'
  have hb' := Bool.toNat_le b'
  have hc' := Bool.toNat_le c'
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair x y = Nat.pair x' y' by omega)
  rw [h a a' (by omega),h b b' (by omega),h c c' (by omega)]

variable {v : Var} {x : Var → Bool}

private theorem bit_iff (v : Var) (l : List Var) :
    (pack l).bits.testBit (key v) = true ↔ v ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons w l ih =>
    simp only [pack,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,key_inj.eq_iff,List.mem_cons]
    tauto

private theorem option_mem (v : Var) (l : List Var) (h : v ∈ l) :
    key v ∈ (pack l).options := by
  induction l with
  | nil => contradiction
  | cons w l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem repeat_false (l : List Var) (h : (l.filter x).length ≤ 1) (hv : x v = true) :
    (pack l).repeated.testBit (key v) = false := by
  induction l with
  | nil => simp [pack]
  | cons w l ih =>
    rw [List.filter_cons] at h
    have hl : (l.filter x).length ≤ 1 := by
      split at h
      · rw [List.length_cons] at h; omega
      · exact h
    simp only [pack,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow,
      ih hl,Bool.false_or]
    by_cases e : w = v
    · subst w
      rw [ite_eq_left hv,List.length_cons] at h
      have he := List.eq_nil_of_length_eq_zero (show (l.filter x).length = 0 by omega)
      have hn : v ∉ l := fun hm => List.filter_eq_nil_iff.mp he v hm hv
      have hf : (pack l).bits.testBit (key v) = false := by simpa only [← Bool.not_eq_true,
        bit_iff] using hn
      rw [hf,Bool.false_and]
    · simp [key_inj.ne e]

private theorem invalid_clear (constraints : List (List Var))
    (h : ∀ l ∈ constraints, (l.filter x).length = 1) (hv : x v = true) :
    (invalid (constraints.map pack)).testBit (key v) = false := by
  induction constraints with
  | nil => simp [invalid]
  | cons l ls ih =>
    rw [List.map_cons,invalid,Nat.testBit_or,repeat_false l (h _ List.mem_cons_self).le hv,
      Bool.false_or,ih]
    exact fun s hs => h s (List.mem_cons_of_mem _ hs)

private def Live (x : Var → Bool) (bad : ℕ) (rows : List Row) :=
  ∀ r ∈ rows, ∃ l : List Var, pack l = r ∧ (l.filter x).length = 1 ∧
    ∀ v ∈ l, x v = true → bad.testBit (key v) = false

variable {bad : ℕ} {rows : List Row}

private theorem selected (h : Live x bad rows) (hr : rows ≠ []) :
    ∃ v, key v ∈ select bad rows ∧ x v = true ∧ bad.testBit (key v) = false := by
  induction rows with
  | nil => contradiction
  | cons r rs ih =>
    rw [select]
    split
    · obtain ⟨l,rfl,hl,he⟩ := h r List.mem_cons_self
      obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp hl
      obtain ⟨hm,hx⟩ := List.mem_filter.mp (show v ∈ l.filter x by rw [hv]; simp)
      exact ⟨v,option_mem _ _ hm,hx,he v hm hx⟩
    · rename_i hn
      exact ih (fun r hs => h r (List.mem_cons_of_mem _ hs))
        (fun e => hn (by simp [e]))

private theorem conflict_clear {w : Var} (h : Live x bad rows)
    (hv : x v = true) (hw : x w = true) (hne : v ≠ w) :
    (conflicts (key v) rows).testBit (key w) = false := by
  induction rows with
  | nil => simp [conflicts]
  | cons r rs ih =>
    have ht := ih (fun r hs => h r (List.mem_cons_of_mem _ hs))
    rw [conflicts]
    split
    · rename_i hr
      rw [Nat.testBit_or,ht,Bool.or_false]
      obtain ⟨l,rfl,hl,_⟩ := h r List.mem_cons_self
      rw [← Bool.not_eq_true,bit_iff]
      intro hm
      obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp hl
      have h₁ := List.mem_filter.mpr ⟨(bit_iff _ _).mp hr,hv⟩
      have h₂ := List.mem_filter.mpr ⟨hm,hw⟩
      rw [hu,List.mem_singleton] at h₁ h₂
      exact hne (h₁.trans h₂.symm)
    · exact ht

private theorem solve_ok (n : ℕ) (h : Live x bad rows) : solve n bad rows = true := by
  induction n generalizing rows bad with
  | zero => rfl
  | succ n ih =>
    rw [solve]
    split
    · rfl
    · rename_i hn
      obtain ⟨v,hm,hv,hb⟩ := selected h (fun he => hn (by simp [he]))
      refine List.any_eq_true.mpr ⟨key v,hm,?_⟩
      rw [hb,Bool.not_false,Bool.true_and]
      apply ih
      intro r hr
      obtain ⟨hr,he⟩ := List.mem_filter.mp hr
      obtain ⟨l,rfl,hl,ht⟩ := h r hr
      refine ⟨l,rfl,hl,fun w hw hx => ?_⟩
      have hne : v ≠ w := by
        rintro rfl
        rw [(bit_iff v l).mpr hw] at he
        contradiction
      rw [Nat.testBit_or,ht _ hw hx,conflict_clear h hv hx hne,Bool.false_or]

end Exact

theorem feasible_ok {constraints : List (List Var)} {x : Var → Bool}
    (h : ∀ row ∈ constraints, (row.filter x).length = 1) : feasible constraints = true := by
  apply Exact.solve_ok (x := x)
  intro r hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  exact ⟨l,rfl,h l hl,fun _ _ hv => Exact.invalid_clear constraints h hv⟩

end Poly.Lift.Restrict
