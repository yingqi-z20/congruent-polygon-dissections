module

public import Poly.TriGrid
public import Poly.TriBoard

@[expose] public section

/-! The six coordinate permutations in §1 of `triangle_more/result/证明.md`.
Barycentric coordinates (x,y,z) stand for xω + yω² + z where ω = root 3.
The first bit of a pose is its parity. A positive arm and a negative
arm are always aligned with the same translation by opposite parities. -/

noncomputable section
namespace Poly.TriChamber
open Set Hepta Complex Common TriBoard Boards
open scoped ComplexConjugate

abbrev Pose := Bool × Fin 3
local notation "ω" => root 3

theorem cube : ω ^ 3 = 1 := (root_primitive (by decide)).pow_eq_one

theorem center : 1 + ω + ω^2 = 0 := by
  simpa [Finset.sum_range_succ] using
    (root_primitive (show 0 < (3:ℕ) by decide)).geom_sum_eq_zero (by decide)

theorem conjugate : conj ω = ω^2 := by
  rw [← inv_eq_conj (show ‖ω‖ = 1 from cis_norm _)]
  exact inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact cube)

theorem conjugate_sq : conj (ω^2) = ω := by rw [← conjugate, conj_conj]

theorem pow_add_index (i j : Fin 3) : ω ^ (i+j).val = ω ^ i.val * ω ^ j.val := by
  rw [Fin.val_add, ← pow_add]
  simpa only [← (root_primitive (show 0 < (3:ℕ) by decide)).eq_orderOf] using
    pow_mod_orderOf ω (i.val+j.val)

theorem pow_neg_index (i : Fin 3) : ω ^ (-i).val = conj (ω ^ i.val) := by
  apply mul_left_cancel₀ (pow_ne_zero i.val (sec_root_ne 3))
  rw [← pow_add_index, add_neg_cancel, Fundamental.root_mul_conj]
  rfl

def compose (p q : Pose) : Pose :=
  (if p.1 then !q.1 else q.1, p.2 + if p.1 then -q.2 else q.2)

theorem sym_compose (p q : Pose) (z : ℂ) :
    sym 3 (compose p q) z = sym 3 p (sym 3 q z) := by
  rcases p with ⟨_ | _, i⟩ <;> rcases q with ⟨_ | _, j⟩ <;>
    simp [sym_apply, compose, pow_add_index, pow_neg_index, mul_assoc]

private theorem compose_inj_aux : ∀ p p' q : Pose, compose p q = compose p' q → p = p' := by
  decide +kernel

theorem compose_inj {p p' q : Pose} (h : compose p q = compose p' q) : p = p' :=
  compose_inj_aux p p' q h

theorem sym_add (p : Pose) (z w : ℂ) :
    sym 3 p (z+w) = sym 3 p z + sym 3 p w := by
  rcases p with ⟨_ | _, i⟩ <;> simp [sym_apply, mul_add]

theorem sym_neg (p : Pose) (z : ℂ) : sym 3 p (-z) = -sym 3 p z := by
  rcases p with ⟨_ | _, i⟩ <;> simp [sym_apply]

theorem sym_scalar (p : Pose) {t : ℂ} (ht : conj t = t) (z : ℂ) :
    sym 3 p (t*z) = t * sym 3 p z := by
  rcases p with ⟨_ | _, i⟩ <;> simp [sym_apply, ht] <;> ring

/-- Lattice displacement, with the missing coordinate chosen to give zero sum. -/
def displacement (d : Point) : ℂ := d.1 * (ω-1) + d.2 * (ω^2-1)

/-- The permutation sending the specified directed arm to (1,0,-1). -/
def align (b : Bool) (k : Fin 3) : Pose :=
  (b, if b then ![1,0,2] k else k)

theorem align_dir (b : Bool) (k : Fin 3) :
    sym 3 (align b k) (displacement (dir b k)) = ω - 1 := by
  have h4 : ω^4 = ω := by rw [pow_succ, cube, one_mul]
  cases b <;> fin_cases k <;>
    norm_num [sym_apply, align, displacement, TriBoard.dir, vec, conjugate, conjugate_sq] <;>
    ring_nf <;> simp [cube, h4] <;> ring

/-- Use the upper board when the fractional parts sum to two. -/
def packKey (b : Bool) (c : Point) : Key := ⟨b,c.1,c.2⟩

theorem packKey_fits {N : ℕ} {b : Bool} {c : Point} :
    (packKey b c).Fits N ↔ c ∈ board N b := Iff.rfl

theorem packKey_inj {b b' : Bool} {c c' : Point}
    (h : packKey b c = packKey b' c') : b = b' ∧ c = c' := by
  simpa [packKey, Prod.ext_iff] using h

/-- Third integer coordinate. -/
def last (N : ℕ) (q : Key) : ℤ := N - (if q.upper then 2 else 1) - q.x - q.y

def weight (N : ℕ) (q : Key) : ℂ :=
  q.x * ω + q.y * ω^2 + last N q

theorem weight_step (N : ℕ) (b : Bool) (c d : Point) (j : ℕ) :
    weight N (packKey b (c+j • d)) =
      weight N (packKey b c) + (j : ℂ) * displacement d := by
  cases b <;> simp [weight, last, packKey, displacement, nsmul_eq_mul] <;> ring

/-- Effects on the three integer parts of a cyclic permutation and
the transposition that fixes the real vertex. -/
def cycle (N : ℕ) (q : Key) : Key := ⟨q.upper, last N q, q.x⟩
def exchange (q : Key) : Key := ⟨q.upper, q.y, q.x⟩

theorem cycle_weight (N : ℕ) (q : Key) :
    weight N (cycle N q) = ω * weight N q := by
  have h : last N (cycle N q) = q.y := by
    cases e : q.upper <;> simp [last, cycle, e] <;> ring
  rw [weight, weight, h]
  simp only [cycle]
  linear_combination -(q.y : ℂ) * cube

theorem exchange_weight (N : ℕ) (q : Key) :
    weight N (exchange q) = conj (weight N q) := by
  have h : last N (exchange q) = last N q := by
    cases e : q.upper <;> simp [last, exchange, e] <;> ring
  rw [weight, weight, h]
  simp only [exchange, map_add, map_mul, map_intCast, conjugate, conjugate_sq]
  ring

private theorem cycle_inj (N : ℕ) : Function.Injective (cycle N) := by
  rintro ⟨b,x,y⟩ ⟨b',x',y'⟩ h
  simp only [cycle, Key.mk.injEq] at h
  obtain ⟨rfl, he, rfl⟩ := h
  simp [last] at he
  rw [he]

private theorem exchange_inj : Function.Injective exchange := by
  intro q q' h
  exact congrArg exchange h

private theorem cycle_fits {N : ℕ} {q : Key} (h : q.Fits N) : (cycle N q).Fits N := by
  rcases q with ⟨b,x,y⟩
  cases b <;> simp only [Key.Fits,cycle,last,Bool.false_eq_true,↓reduceIte] at * <;>
    exact ⟨by omega,by omega,by omega⟩

private theorem exchange_fits {N : ℕ} {q : Key} (h : q.Fits N) : (exchange q).Fits N :=
  ⟨h.2.1, h.1, (add_comm q.y q.x).trans_lt h.2.2⟩

def permute (N : ℕ) (p : Pose) (q : Key) : Key :=
  let t := if p.1 then exchange q else q
  match p.2 with
  | 0 => t
  | 1 => cycle N t
  | _ => cycle N (cycle N t)

theorem permute_weight (N : ℕ) (p : Pose) (q : Key) :
    weight N (permute N p q) = sym 3 p (weight N q) := by
  rcases p with ⟨b,i⟩
  cases b <;> fin_cases i <;> simp [permute, cycle_weight, exchange_weight, sym_apply, sq, mul_assoc]

theorem permute_fits {N : ℕ} (p : Pose) {q : Key} (h : q.Fits N) : (permute N p q).Fits N := by
  have ht : (if p.1 then exchange q else q).Fits N := by
    split
    · exact exchange_fits h
    · exact h
  rcases p with ⟨b,i⟩
  fin_cases i
  · exact ht
  · exact cycle_fits ht
  · exact cycle_fits (cycle_fits ht)

theorem permute_inj (N : ℕ) (p : Pose) : Function.Injective (permute N p) := by
  have ht : Function.Injective (fun q => if p.1 then exchange q else q) := by
    cases e : p.1
    · exact Function.injective_id
    · exact exchange_inj
  rcases p with ⟨b,i⟩
  fin_cases i
  · exact ht
  · exact (cycle_inj N).comp ht
  · exact (cycle_inj N).comp ((cycle_inj N).comp ht)

theorem permute_upper (N : ℕ) (p : Pose) (q : Key) : (permute N p q).upper = q.upper := by
  rcases p with ⟨b,i⟩
  cases b <;> fin_cases i <;> rfl

end Poly.TriChamber
