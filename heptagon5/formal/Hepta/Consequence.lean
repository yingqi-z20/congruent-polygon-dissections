module
public import Hepta.MatrixTerm

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open High

namespace Term

def constant (N : ℕ) : Term → Rad
  | .zero => .lit 0
  | .one => .lit 1
  | .var _ => .lit 0
  | .root j => .power N j
  | .num k => k.hi N
  | .add a b => (constant N a).plus (constant N b)
  | .mul a b => .times N (constant N a) (constant N b)
  | .neg a => (constant N a).neg

theorem constant_ok {z : ℂ} (hz : IsPrimitiveRoot z 42) (N : ℕ) (u : Term) :
    (u.constant N).Ok z N (u.ev z 0) := by
  induction u with
  | zero => exact .zero
  | one => exact .one
  | var _ => exact .zero
  | root j => exact .power hz j
  | num c => exact NumK.hi_ok hz N c
  | add _ _ h g => exact h.plus g
  | mul _ _ h g => exact h.times g
  | neg _ h => exact h.neg

def direct (u : Term) : Bool := (u.constant (2^160)).test (2^160)

theorem direct_ok {z : ℂ} (hz : IsPrimitiveRoot z 42) {u : Term} (h : u.direct) :
    u.ev z 0 = 0 := (constant_ok hz (2^160) u).vanish hz (by decide) h

end Term

def Valid (z : ℂ) (x : Fin 6 → ℂ) (u : List Term) := ∀ t ∈ u, t.ev z x = 0

theorem valid_append {z : ℂ} {x : Fin 6 → ℂ} {u v : List Term} :
    Valid z x (u++v) ↔ Valid z x u ∧ Valid z x v := by simp [Valid]; grind

def proveAll (m : Mac) (c : Curve) (u v : List Term) : Bool :=
  c.check && (u++v).all (Term.test c) &&
  m.check c.chart (u.map Term.bottom) &&
  v.all (fun t => m.covers t.bottom)

theorem proveAll_ok {z : ℂ} (hz : IsPrimitiveRoot z 42) {x : Fin 6 → ℂ} (hx : x ≠ 0)
    {u v : List Term} {m : Mac} {c : Curve} (h : proveAll m c u v) (hu : Valid z x u) :
    Valid z x v := by
  simp only [proveAll,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨hc,ht⟩,hm⟩,hb⟩ := h
  obtain ⟨A,a,b,X,y,hy⟩ := Curve.build hz hc
  have he : ∀ p ∈ u.map Term.bottom, Pairing z x y p 0 0 := by
    intro p hp
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hp
    have hh := Term.checked hz hy x (ht t (List.mem_append_left _ ht'))
    rwa [hu t ht'] at hh
  obtain ⟨f,hf⟩ := Mac.unique hz hy.curve he hm
  exact fun t ht' => Mac.imply hx hf
    (Term.checked hz hy x (ht t (List.mem_append_right _ ht'))) (hb t ht')

end Hepta.Pack

