module

public import Poly.SignedFlowSteps

@[expose] public section

/-! Legal walks which work simultaneously on an entire mask K. Each
edge is used either forwards or backwards. All points of K undergo
the same list of translations. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex
open scoped Classical

variable {n p q l m j k : ℕ} [NeZero p] [NeZero q] {G : Graph n p q}
variable {K : Set ℂ} {u v w : Node p q} {x y : ℂ}

inductive Edge (G : Graph n p q) (K : Set ℂ) : Node p q → Node p q → Prop
  | forward (i : Fin n) (d : ℂ) (h : ∀ z ∈ K, G.legal i (z+d)) :
      Edge G K (d,G.src i) (d+G.step i,G.dst i)
  | backward (i : Fin n) (d : ℂ) (h : ∀ z ∈ K, G.legal i (z+d)) :
      Edge G K (d+G.step i,G.dst i) (d,G.src i)

inductive Walk (G : Graph n p q) (K : Set ℂ) : ℕ → Node p q → Node p q → Prop
  | nil (a) : Walk G K 0 a a
  | snoc {a b c l} (h : Walk G K l a b) (e : Edge G K b c) : Walk G K (l+1) a c

theorem Edge.symm (e : G.Edge K u v) : G.Edge K v u := by
  cases e with
  | forward i d h => exact .backward i d h
  | backward i d h => exact .forward i d h

theorem Walk.append (h : G.Walk K l u v) (h' : G.Walk K m v w) : G.Walk K (l+m) u w := by
  induction h' with
  | nil => exact h
  | snoc _ e ih => exact (ih h).snoc e

theorem Walk.symm (h : G.Walk K l u v) : G.Walk K l v u := by
  induction h with
  | nil => exact .nil _
  | @snoc _ _ _ l _ e ih =>
    rw [Nat.add_comm]
    exact ((Walk.nil _).snoc e.symm).append ih

theorem Edge.step_bound (e : G.Edge K u v) (hu : u.1 ∈ G.disk k) : v.1 ∈ G.disk (k+1) := by
  cases e with
  | forward i d _ => exact disk_plus hu i
  | backward i d _ => simpa using disk_minus hu i

theorem Walk.bound (h : G.Walk K l u v) (hu : u.1 ∈ G.disk k) : v.1 ∈ G.disk (k+l) := by
  induction h with
  | nil => exact hu
  | snoc _ e ih => exact e.step_bound (ih hu)

/-- All admissibility bits for displacements of length at most k. -/
def view (G : Graph n p q) (k : ℕ) (z : ℂ) (d : G.disk k) (c : Layer p q) :=
  z+d.val ∈ G.area c

def viewCost (n p q k : ℕ) := (2*n+1)^k * ((p+q)*(n*3+n*3))

omit [NeZero p] [NeZero q] in
theorem view_cost (G : Graph n p q) (k : ℕ) : Cost (viewCost n p q k) (G.view k) := by
  have h (d : G.disk k) : Cost ((p+q)*(n*3+n*3)) (fun z c => z+d.val ∈ G.area c) := by
    simpa only [Layer,Fintype.card_sum,Fintype.card_fin] using
      Cost.family (fun c => (G.area_tests c).shift d.val)
  apply (Cost.family h).mono
  simp only [Fintype.card_coe,viewCost]
  exact Nat.mul_le_mul_right _ (G.card_disk k)

omit [NeZero p] [NeZero q] in
theorem view_eq (h : G.view m x = G.view m y) {d : ℂ} (hd : d ∈ G.disk m) (c : Layer p q) :
    x+d ∈ G.area c ↔ y+d ∈ G.area c :=
  iff_of_eq (congrFun (congrFun h ⟨d,hd⟩) c)

private theorem lift_step {d : ℂ} {i : Fin n} (h : ∀ z ∈ ({x} : Set ℂ), G.legal i (z+d))
    (hv : ∀ z ∈ K, G.view m x = G.view m z)
    (ha : d ∈ G.disk m) (hb : d+G.step i ∈ G.disk m) :
    ∀ z ∈ K, G.legal i (z+d) := by
  intro z hz
  have h' := h x (mem_singleton _)
  rw [legal,add_assoc] at h' ⊢
  exact ⟨(view_eq (hv z hz) ha (G.src i)).mp h'.1,(view_eq (hv z hz) hb (G.dst i)).mp h'.2⟩

theorem Edge.lift (e : G.Edge {x} u v) (hv : ∀ z ∈ K, G.view m x = G.view m z)
    (ha : u.1 ∈ G.disk m) (hb : v.1 ∈ G.disk m) : G.Edge K u v := by
  cases e with
  | forward i d h => exact .forward i d (lift_step h hv ha hb)
  | backward i d h => exact .backward i d (lift_step h hv hb ha)

/-- Uniformize an arbitrary pointwise path. The path selector need not
have any regularity. Its chosen directions work on the whole sign cell. -/
theorem Walk.lift (h : G.Walk {x} l u v) (hu : u.1 ∈ G.disk k) (hl : k+l ≤ m)
    (hv : ∀ z ∈ K, G.view m x = G.view m z) : G.Walk K l u v := by
  induction h with
  | nil => exact .nil _
  | snoc h e ih =>
    have hb := h.bound hu
    exact (ih hu (by omega)).snoc (e.lift hv (disk_mono hb (by omega))
      (disk_mono (e.step_bound hb) (by omega)))

def relative (x : ℂ) (u : Node p q) : Node p q := (u.1-x,u.2)

theorem Edge.relative (e : G.Edge {0} u v) (x : ℂ) :
    G.Edge {x} (relative x u) (relative x v) := by
  have h' (i : Fin n) (d : ℂ) (h : ∀ z ∈ ({0}:Set ℂ), G.legal i (z+d)) :
      ∀ z ∈ ({x} : Set ℂ), G.legal i (z+(d-x)) := by
    rintro _ rfl
    simpa using h 0 (mem_singleton _)
  cases e with
  | forward i d h =>
    simp only [relative,show d+G.step i-x = d-x+G.step i by ring]
    exact .forward _ _ (h' i d h)
  | backward i d h =>
    simp only [relative,show d+G.step i-x = d-x+G.step i by ring]
    exact .backward _ _ (h' i d h)

theorem Walk.relative (h : G.Walk {0} l u v) (x : ℂ) :
    G.Walk {x} l (relative x u) (relative x v) := by
  induction h with
  | nil => exact .nil _
  | snoc _ e ih => exact ih.snoc (e.relative x)

/-- The actual path input from §1 of families/环面流.md. The folded
representative always lies on source layer zero. No instructions for
choosing the folding paths or torus steps are needed. -/
structure Routes (G : Graph n p q) (R : ℕ) where
  rep : ℂ → ℂ
  inside : ∀ x, rep x ∈ frame n 1
  fold : ∀ x c, x ∈ G.area c →
    ∃ l ≤ R, G.Walk {0} l (x,c) (rep x,.inl 0)
  step : ∀ x i, ∃ l ≤ R, G.Walk {0} l (rep x,.inl 0) (rep (x+G.step i),.inl 0)

/-- An anchor only needs to be some nearby source point. It need not
be the folded representative. This extra field is obtained directly
from the step parameters in SignedFlowGrid. -/
structure Folding (G : Graph n p q) (M : ℝ) (k R : ℕ) extends G.Routes R where
  near : ∀ x, ‖x‖ ≤ M → ∃ d ∈ G.disk k, x+d ∈ frame n 1

variable {M : ℝ} {R : ℕ} (F : G.Folding M k R)

theorem Folding.word {d : ℂ} (hd : d ∈ G.disk j) (x : ℂ) :
    ∃ l ≤ j*R, G.Walk {0} l (F.rep x,.inl 0) (F.rep (x+d),.inl 0) := by
  induction j generalizing d with
  | zero =>
    simp only [disk,Finset.mem_singleton] at hd
    rw [hd,add_zero]
    exact ⟨0,by simp,.nil _⟩
  | succ j ih =>
    obtain ⟨a,e,he,rfl⟩ := G.mem_disk.mp hd
    obtain ⟨l,hl,h⟩ := ih he
    rw [← add_assoc,Nat.succ_mul]
    rcases a with _|⟨_|_,i⟩
    · simp only [offset,add_zero]
      exact ⟨l,by omega,h⟩
    · obtain ⟨b,hb,h'⟩ := F.step (x+e) i
      exact ⟨_,Nat.add_le_add hl hb,h.append h'⟩
    · obtain ⟨b,hb,h'⟩ := F.step (x+e+-G.step i) i
      rw [neg_add_cancel_right] at h'
      exact ⟨_,Nat.add_le_add hl hb,h.append h'.symm⟩

include F in
theorem Folding.connect (hu : u.1 ∈ G.area u.2) (hv : v.1 ∈ G.area v.2)
    (hd : v.1-u.1 ∈ G.disk j) :
    ∃ l ≤ (j+2)*R, G.Walk {0} l u v := by
  obtain ⟨a,ha,pa⟩ := F.fold _ _ hu
  obtain ⟨b,hb,pb⟩ := F.fold _ _ hv
  obtain ⟨c,hc,pc⟩ := F.word hd u.1
  rw [add_sub_cancel] at pc
  exact ⟨_,by rw [Nat.add_mul]; omega,(pa.append pc).append pb.symm⟩

end Poly.Signed.Flow.Graph
