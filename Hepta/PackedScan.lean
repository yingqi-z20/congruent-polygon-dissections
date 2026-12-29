module
public import Hepta.PackedSize

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

set_option maxHeartbeats 2000000

theorem nForce_eq {α : Type} (n) (f : ℕ → α) : nForce n f = f n := by cases n <;> rfl
theorem iForce_eq {α : Type} (z) (f : ℤ → α) : iForce z f = f z := by
  cases z <;> simp only [iForce,nForce_eq]

theorem pr_eq (x j : ℤ) (n : ℕ) : pr x j n = project x j n := by
  simp only [pr,iForce_eq,nForce_eq,project,Ratio.round,Nat.mod_mod,Nat.mod_add_mod]

def raw (v : Form) := code v.a v.c v.x v.y v.e

theorem raw_flip (v : Form) : raw v.flip = -raw v := by
  simp only [raw,Form.flip,code]
  ring

theorem raw_add (v w : Form) : raw (v.add w) = raw v + raw w := by
  simp only [raw,Form.add,code]
  ring

def plain (v : Weight) : ℤ := 50*v.a+50*v.c+yCost*v.p+50*v.e

theorem clean (r : Cord) (j : ℤ) :
    0 ≤ (r.weight j).c ∧ 0 ≤ (r.weight j).p ∧ 0 ≤ (r.weight j).e := by
  induction r generalizing j with
  | seed i a => simp [Cord.weight]
  | roll s r ih => exact ih _
  | tilt k r ih => exact ih _
  | move b neg r ih =>
    have h := ih j
    cases b <;> simp only [Cord.weight,Weight.inc]
    · exact ⟨add_nonneg h.1 (mul_self_nonneg _),h.2⟩
    · exact ⟨h.1,add_nonneg h.2.1 (mul_self_nonneg _),h.2.2⟩
    exact ⟨h.1,h.2.1,add_nonneg h.2.2 (mul_self_nonneg _)⟩

theorem price (r : Cord) (j : ℤ) : plain (r.weight j) = cost (r.weight j) := by
  obtain ⟨a,b,c⟩ := clean r j
  rw [cost,plain,abs_of_nonneg a,abs_of_nonneg b,abs_of_nonneg c]
  rfl

theorem move_price (v : Weight) (b : Part) (j : ℤ) (n : ℕ) (u : Segment) :
    plain (v.inc b j)=plain v+(addAtom u j n b).w := by
  cases b <;> simp only [plain,Weight.inc,addAtom] <;> ring

structure Reads (p : Coded) (l r : Form) : Prop where
  eq : p.n=raw l+B*raw r
  left : l.err=p.m
  right : r.err=p.m

theorem add_reads (u : Segment) (j : ℤ) (n : ℕ) (b : Part) :
    Reads (addAtom u j n b) (plus u.l j b n) (plus u.r j b n) := by
  have h₁ : D1=4096*B^3 := by decide +kernel
  have h₂ : D2=4096*B^6 := by decide +kernel
  have h₃ : D3=4096*B^9 := by decide +kernel
  have h₄ : D4=4096*B^12 := by decide +kernel
  cases b <;> constructor <;> try rfl
  all_goals simp only [addAtom,two,pr_eq,raw,code,plus,h₁,h₂,h₃,h₄]; ring

theorem correct (u : Segment) (r : Cord) (n : ℕ) (j : ℤ) :
    Reads (scan u r n j) (r.read u.l n j) (r.read u.r n j) ∧
    (scan u r n j).w = plain (r.weight j) := by
  induction r generalizing n j with
  | seed i a =>
    refine ⟨⟨?_,rfl,rfl⟩,?_⟩
    · simp only [scan,two,pr_eq,Cord.read,first,raw,code]
      ring
    simp [scan,plain,Cord.weight]
  | roll s r ih => exact ih _ _
  | tilt k r ih => exact ih _ _
  | move b neg r ih =>
    obtain ⟨⟨he,hl,hr⟩,hp⟩ := ih n j
    obtain ⟨fe,fl,fr⟩ := add_reads u j n b
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · cases neg <;> simp only [scan,Cord.read,Bool.false_eq_true,ite_true,ite_false,
        raw_add,raw_flip,he,fe] <;> ring
    · cases neg <;> simp only [scan,Cord.read,Bool.false_eq_true,ite_true,ite_false,
        Form.add,Form.flip,hl,fl,Int.natCast_add]
    · cases neg <;> simp only [scan,Cord.read,Bool.false_eq_true,ite_true,ite_false,
        Form.add,Form.flip,hr,fr,Int.natCast_add]
    · simp only [scan,Cord.weight,move_price _ _ _ n u,hp]

end Hepta.Offset.Dual.Packed
