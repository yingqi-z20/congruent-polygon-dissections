module

public import Rounding.Local
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

/-! The original closed-walk hypothesis of Lemma E. Each step records an
edge identity and a direction. Parallel edges, loops, immediate reversals and
repeated traversals all retain their multiplicities. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type}

/-- True means following the reference orientation. -/
inductive Trip (G : Graph V E) : V → V → List (E × Bool) → Prop
  | nil (x) : Trip G x x []
  | forward (e : E) {y : V} {p} : Trip G (G.dst e) y p → Trip G (G.src e) y ((e,true)::p)
  | reverse (e : E) {y : V} {p} : Trip G (G.src e) y p → Trip G (G.dst e) y ((e,false)::p)

def Circuit (G : Graph V E) (p : List (E × Bool)) : Prop := ∃ x, G.Trip x x p

/-- Forward count minus reverse count. -/
def net (p : List (E × Bool)) (e : E) : ℝ := (p.count (e,true) : ℝ) - p.count (e,false)

/-- Both directions incur the full charge for every traversal. -/
def uses (p : List (E × Bool)) (e : E) : ℕ := p.count (e,true) + p.count (e,false)

/-- An arbitrary indexed family. Different indices may describe the same
walk. Both sums are unconditional and taken separately at every edge. -/
def CircuitSum (G : Graph V E) (k : ℕ) (M : ℝ) (z : E → ℝ) : Prop :=
  ∃ (ι : Type) (p : ι → List (E × Bool)) (a : ι → ℝ),
    (∀ i, G.Circuit (p i) ∧ (p i).length ≤ k) ∧
    (∀ e, HasSum (fun i => a i * net (p i) e) (z e)) ∧
    ∀ e, ∃ m : ℝ, HasSum (fun i => |a i| * uses (p i) e) m ∧ m ≤ M

/-- Edges traversed in either direction, even when the net contribution vanishes. -/
def traceSet (p : List (E × Bool)) : Finset E := (p.map Prod.fst).toFinset

@[simp] theorem trace_cons (e : E) (b : Bool) (p : List (E × Bool)) :
    traceSet ((e,b)::p) = insert e (traceSet p) := by simp [traceSet]

theorem net_mem {p : List (E × Bool)} {e : E} (h : net p e ≠ 0) : e ∈ traceSet p := by
  by_contra he
  have hn (b : Bool) : (e,b) ∉ p := fun hb =>
    he (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hb))
  exact h (by simp [net, List.count_eq_zero_of_not_mem (hn true),
    List.count_eq_zero_of_not_mem (hn false)])

theorem abs_net_le (p : List (E × Bool)) (e : E) : |net p e| ≤ (uses p e : ℝ) := by
  unfold net uses
  rw [Nat.cast_add]
  simpa only [Nat.abs_cast] using
    abs_sub (p.count (e,true) : ℝ) (p.count (e,false) : ℝ)

theorem net_forward (e a : E) (p : List (E × Bool)) :
    net ((e,true)::p) a = (if a = e then 1 else 0) + net p a := by
  by_cases ha : a = e
  · subst a
    simp [net]
    ring
  · simp [net, ha, Ne.symm ha]

theorem net_reverse (e a : E) (p : List (E × Bool)) :
    net ((e,false)::p) a = (if a = e then -1 else 0) + net p a := by
  by_cases ha : a = e
  · subst a
    simp [net]
    ring
  · simp [net, ha, Ne.symm ha]

variable {G : Graph V E} {x y : V} {S : Finset E} {p : List (E × Bool)}

/-- Summing a vertex potential along the list telescopes with the correct signs. -/
theorem Trip.chain (h : G.Trip x y p) (hs : traceSet p ⊆ S) :
    G.Chain S (net p) x y := by
  induction h with
  | nil x => simp [Chain, net]
  | forward e h ih =>
    obtain ⟨he,hsub⟩ := Finset.insert_subset_iff.mp ((trace_cons ..) ▸ hs)
    intro q
    simp only [net_forward, add_mul, Finset.sum_add_distrib, ih hsub q]
    rw [Finset.sum_eq_single_of_mem e he]
    · rw [ite_eq_left rfl]
      ring
    · intro a _ ha
      simp [ha]
  | reverse e h ih =>
    obtain ⟨he,hsub⟩ := Finset.insert_subset_iff.mp ((trace_cons ..) ▸ hs)
    intro q
    simp only [net_reverse, add_mul, Finset.sum_add_distrib, ih hsub q]
    rw [Finset.sum_eq_single_of_mem e he]
    · rw [ite_eq_left rfl]
      ring
    · intro a _ ha
      simp [ha]

theorem Circuit.bal (h : G.Circuit p) (hs : traceSet p ⊆ S) : G.Bal S (net p) := by
  obtain ⟨x,hx⟩ := h
  intro q
  exact (hx.chain hs q).trans (sub_self _)

variable {B d k : ℕ} (A : Atlas G d B)

private def Within (x : V) (p : List (E × Bool)) : Prop :=
  (∀ e ∈ traceSet p, A.ρ x (G.src e) ≤ p.length) ∧
  (∀ e ∈ traceSet p, ∀ f ∈ traceSet p, A.ρ (G.src e) (G.src f) ≤ p.length)

private theorem within_cons {e : E} {b : Bool} (h : Within A y p)
    (hxy : A.ρ x y ≤ 1) (hx : A.ρ x (G.src e) ≤ 1)
    (hy : A.ρ (G.src e) y ≤ 1) : Within A x ((e,b)::p) := by
  have reach (u) (hu : A.ρ u y ≤ 1) (f) (hf : f ∈ traceSet p) :
      A.ρ u (G.src f) ≤ p.length+1 := by
    have ht := A.geom.tri u y (G.src f)
    have hd := h.1 f hf
    omega
  simp only [Within, trace_cons, Finset.mem_insert, List.length_cons]
  constructor
  · rintro f (rfl | hf)
    · omega
    · exact reach x hxy f hf
  · rintro f (rfl | hf) g (rfl | hg)
    · rw [A.geom.refl]
      omega
    · exact reach _ hy g hg
    · rw [A.geom.symm]
      exact reach _ hy f hf
    · exact (h.2 f hf g hg).trans (Nat.le_succ _)

private theorem Trip.within (h : G.Trip x y p) : Within A x p := by
  induction h with
  | nil => simp [Within, traceSet]
  | forward e _ ih =>
    have h0 : A.ρ (G.src e) (G.src e) ≤ 1 := by rw [A.geom.refl]; decide
    exact within_cons A ih (A.hop e) h0 (A.hop e)
  | reverse e _ ih =>
    have h0 : A.ρ (G.src e) (G.src e) ≤ 1 := by rw [A.geom.refl]; decide
    have h1 : A.ρ (G.dst e) (G.src e) ≤ 1 := by rw [A.geom.symm]; exact A.hop e
    exact within_cons A ih h1 h1 h0

/-- The diameter bound uses just the length of the list. No factor two
from going back to the start of the walk is needed. -/
theorem Circuit.span (h : G.Circuit p) (hk : p.length ≤ k) (c : V)
    {e f : E} (he : e ∈ traceSet p) (hf : f ∈ traceSet p) :
    A.π c (G.src f) ∈ box (A.π c (G.src e)) (B*k) := by
  obtain ⟨x,hx⟩ := h
  have hd := (hx.within A).2 e he f hf
  apply mem_box.mpr
  intro j
  exact (mem_box.mp (A.geom.upper c _ _) j).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_left B (hd.trans hk)))

end Rounding.Graph
