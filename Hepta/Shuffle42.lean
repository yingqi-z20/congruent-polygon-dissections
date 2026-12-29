module
public import Hepta.Catalog42

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Gr Function

def side (f : Bool) (i : Fin 5) : Bool := ![false,false,false,true,!f] i

def Order.move (o : Order) (i : Fin 5) : Fin 5 := ![o.i,o.j,o.k,o.u,o.v] i

def Order.ok (o : Order) (f : Bool) : Bool :=
  decide ((∀ i j : Fin 5, o.move i = o.move j → i = j) ∧
    (∀ i, side f (o.move i) = side f i))

theorem valid_table : ∀ f, (orders f).all (fun o => o.ok f) = true := by decide +kernel

variable {f b : Bool} {o : Order} {g : Fin 5 → Placement}
    {D : Diagram g 42} {z : ℂ} {w : Word}

theorem valid_order (h : o ∈ orders f) :
    Bijective o.move ∧ (∀ i, side f (o.move i) = side f i) := by
  have hh := List.all_eq_true.mp (valid_table f) o h
  dsimp only [Order.ok] at hh
  obtain ⟨ha,hb⟩ := of_decide_eq_true hh
  exact ⟨Finite.injective_iff_bijective.mp (fun {x y} => ha x y),hb⟩

theorem valid_multiplier {u v : ℕ} (h : (u,v) ∈ multipliers) :
    v.Coprime 42 ∧ u*v%42 = 1 := by
  have hl : multipliers.all (fun t => decide (t.2.Coprime 42 ∧ t.1*t.2%42 = 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hl _ h)

theorem sign (n : Names g b f) (i) :
    (g (n.e i)).rev = if side f i then !b else b := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact n.first
  · exact n.second
  · exact n.third
  · exact n.fourth
  · cases f <;> exact n.fifth

def rename (n : Names g b f) (h : o ∈ orders f) : Names g b f where
  e := (Equiv.ofBijective o.move (valid_order h).1).trans n.e
  first := (sign n (o.move 0)).trans (by rw [(valid_order h).2]; rfl)
  second := (sign n (o.move 1)).trans (by rw [(valid_order h).2]; rfl)
  third := (sign n (o.move 2)).trans (by rw [(valid_order h).2]; rfl)
  fourth := (sign n (o.move 3)).trans (by rw [(valid_order h).2]; rfl)
  fifth := (sign n (o.move 4)).trans (by rw [(valid_order h).2]; cases f <;> rfl)

theorem Word.read_eq (w : Word) (i) : w.read i = w.atSlot i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Word.lt (hw : w.Small) (i) : w.read i < 42 := by
  obtain ⟨ha,hb,hc⟩ := hw
  unfold Word.read
  split_ifs <;> omega

theorem diff (hz : IsPrimitiveRoot z 42) {u v : ℕ} (h : u*v%42 = 1) {x y : ℕ}
    (hy : y < 42) : z^x / z^y = (z^v)^between u x y := by
  have h₁ : (z^v)^42 = 1 := by rw [pow_right_comm,hz.pow_eq_one,one_pow]
  have h₂ : (z^v)^u = z := by
    rw [← pow_mul,mul_comm,← pow_mod_eq hz.pow_eq_one,h,pow_one]
  rw [between,pow_mod_eq h₁,pow_mul,h₂,div_eq_iff (pow_ne_zero _ (hz.ne_zero (by decide)))]
  rw [← pow_add,Nat.sub_add_cancel (by omega),pow_add,hz.pow_eq_one,mul_one]

variable {n : Names g b f}

theorem Spelling.change (s : Spelling n D z w) (ho : o ∈ orders f) {u v : ℕ}
    (h : (u,v) ∈ multipliers) :
    ∃ D' : Diagram g 42, Spelling (rename n ho) D' (z^v) (Q42.change w f o u) := by
  let p := rename n ho
  have ha (i) : D.values (p.e i) = z^(w.read (o.move i)) := by
    rw [Word.read_eq]; exact s.val _
  have nz (i) : D.values i ≠ 0 := Circle.coe_ne_zero _
  obtain ⟨hc,hu⟩ := valid_multiplier h
  obtain ⟨D',h₁,h₂⟩ := D.reanchor p.first p.fourth
  refine ⟨D',(s.prim.pow_iff_coprime (by decide) v).mpr hc,?_,fun i => ?_⟩
  · exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  change D'.values (p.e i) = _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [h₁ _ p.first,div_self (nz _)]
    exact (pow_zero _).symm
  · rw [h₁ _ p.second,ha,ha]; exact diff s.prim hu (Word.lt s.small (o.move 0))
  · rw [h₁ _ p.third,ha,ha]; exact diff s.prim hu (Word.lt s.small (o.move 0))
  · rw [h₂ _ p.fourth,div_self (nz _)]
    exact (pow_zero _).symm
  · have he := p.fifth
    by_cases hf : f = true
    · rw [ite_eq_left hf] at he
      rw [h₁ _ he,ha,ha]
      change _ = (z^v)^between u (w.read o.v) (if f then w.read o.i else w.read o.u)
      rw [ite_eq_left hf]; exact diff s.prim hu (Word.lt s.small o.i)
    · rw [ite_eq_right hf] at he
      rw [h₂ _ he,ha,ha]
      change _ = (z^v)^between u (w.read o.v) (if f then w.read o.i else w.read o.u)
      rw [ite_eq_right hf]; exact diff s.prim hu (Word.lt s.small o.u)

end Hepta.Q42
