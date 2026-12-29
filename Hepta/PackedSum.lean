module
public import Hepta.PackedCheck

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

set_option maxHeartbeats 2000000

structure Bound (m : ℕ) (r : Row) : Prop where
  a : |r.a| ≤ (m:ℤ)
  c : |r.c| ≤ (m:ℤ)
  x : |r.x| ≤ (m:ℤ)
  y : |r.y| ≤ (m:ℤ)
  e : |r.e| ≤ (m:ℤ)

structure Coupled (d : Cell) (v : Chord) : Prop where
  eq : d.n = row v.a + B*row v.b
  l : Bound d.m v.a
  r : Bound d.m v.b

structure Good (d : Cell) (q : Quad) : Prop where
  eq : d.n = quad q
  l : Bound d.m q.l
  m : Bound d.m q.m
  r : Bound d.m q.r

namespace Bound
variable {a b : Row} {m n : ℕ}

theorem zero : Bound 0 .zero := by
  constructor <;> simp [Row.zero]

theorem add (ha : Bound m a) (hb : Bound n b) : Bound (m+n) (a.add b) := by
  have h {x y : ℤ} (hx : |x|≤m) (hy : |y|≤n) : |x+y| ≤ ((m+n:ℕ):ℤ) := by
    rw [Int.natCast_add]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  exact ⟨h ha.a hb.a,h ha.c hb.c,h ha.x hb.x,h ha.y hb.y,h ha.e hb.e⟩

theorem times (ha : Bound m a) (k : ℕ) : Bound (m*k) (a.times k) := by
  have h {x : ℤ} (hx : |x|≤m) : |k*x| ≤ ((m*k:ℕ):ℤ) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Int.natCast_mul,mul_comm (m:ℤ)]
    exact mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg k)
  exact ⟨h ha.a,h ha.c,h ha.x,h ha.y,h ha.e⟩

theorem enlarge (ha : Bound m a) (h : m ≤ n) : Bound n a :=
  let he : (m:ℤ) ≤ (n:ℤ) := by exact_mod_cast h
  ⟨ha.a.trans he,ha.c.trans he,ha.x.trans he,ha.y.trans he,ha.e.trans he⟩

end Bound

theorem row_add (a b : Row) : row (a.add b)=row a+row b := by
  simp only [row,code,Row.add]
  ring

theorem row_scale (a : Row) (k : ℕ) : row (a.times k)=row a*k := by
  simp only [row,code,Row.times]
  ring

theorem Good.zero : Good ⟨0,0⟩ .zero := by
  exact ⟨by simp [quad,Quad.zero,row,Row.zero,code],Bound.zero,Bound.zero,Bound.zero⟩

theorem Good.next {d c : Cell} {v : Chord} {q : Quad} (h : Good d q)
    (hc : Coupled c v) (a b : ℕ) :
    Good ⟨d.n+c.n*(a+(b <<< 112) : ℕ),d.m+c.m*(a+b)⟩ ((Quad.term v a b).add q) := by
  have swap : d.m+c.m*(a+b)=c.m*(a+b)+d.m := Nat.add_comm ..
  refine ⟨?_,?_,?_,?_⟩
  · have size : ((2^112:ℕ):ℤ)=B := by decide +kernel
    simp only [quad,Quad.add,Quad.term,row_add,row_scale,h.eq,hc.eq,Nat.shiftLeft_eq,
      Int.natCast_add,Int.natCast_mul,size]
    ring
  · rw [swap]
    exact ((hc.l.times a).enlarge (Nat.mul_le_mul_left _ (Nat.le_add_right a b))).add h.l
  · rw [swap, Nat.add_comm a b, Nat.mul_add]
    exact ((hc.l.times b).add (hc.r.times a)).add h.m
  · rw [swap]
    exact ((hc.r.times b).enlarge (Nat.mul_le_mul_left _ (Nat.le_add_left b a))).add h.r

def Same (a : Option Cell) (b : Option Chord) : Prop :=
  match a,b with
  | none,none => True
  | some u,some v => Coupled u v
  | _,_ => False

theorem same_at {a b} (h : List.Forall₂ Coupled a b) (i : ℕ) : Same a[i]? b[i]? := by
  induction h generalizing i with
  | nil => simp [Same]
  | cons hx _ ih =>
    cases i with
    | zero => exact hx
    | succ n => simpa only [List.getElem?_cons_succ] using ih n

theorem count_ok {a b} (h : List.Forall₂ Coupled a b) (u : Ray) :
    Good (count a u) (sum b u) := by
  induction u with
  | nil => exact Good.zero
  | cons t ts ih =>
    have hi := same_at h t.i
    rw [count,sum]
    cases ha : a[t.i]? <;> cases hb : b[t.i]? <;> simp only [ha,hb,Same] at hi
    all_goals first | exact ih | exact ih.next hi t.a t.b

theorem check_ok {a b} (h : List.Forall₂ Coupled a b) {u : Ray} (hc : check (count a u)) :
    (sum b u).pass := by
  obtain ⟨he,hl,hm,hr⟩ := count_ok h u
  apply kernel_check _ _ he _ hc
  intro x hx
  simp only [grid,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  all_goals cases hl; cases hm; cases hr; assumption

end Hepta.Offset.Dual.Packed
