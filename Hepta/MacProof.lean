module
public import Hepta.PackedGrid

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


/-- The h basis coordinates and a collection of Macaulay rows. -/
structure Chart where
  h : ℕ
  a : Fin 6
  b : Fin 6

structure Mac where
  g : Grid
  deg : ℕ
  lifts : List (List ℕ)
  inv : List ℕ

def Chart.key (c : Chart) (d j : ℕ) := (variableKey c.a)^(d-j) * (variableKey c.b)^j

def Mac.matrix (m : Mac) (c : Chart) (eqs : List Sparse) : List Grid.Result :=
  ((List.range c.h).map fun j =>
    let w := c.key m.deg j
    ⟨base^(m.g.index w),1,m.g.found w⟩) ++
  ((eqs.zip m.lifts).flatMap fun r => r.2.map fun w =>
    let a := m.g.emit w r.1
    ⟨a.p,a.size,decide (w≠0) && a.ok⟩)

def Mac.check (m : Mac) (c : Chart) (eqs : List Sparse) :=
  let r := m.matrix c eqs
  r.all Grid.checked && full m.g.n (r.map Grid.Result.p) m.inv

def Mac.covers (m : Mac) (p : Sparse) : Bool :=
  (List.finRange 6).all fun i =>
    Grid.checked (m.g.emit ((variableKey i)^(m.deg-2)) p)

variable {A : Type*} [CommRing A] [Algebra ℂ A] {z : ℂ} {x : Fin 6 → ℂ} {y : Fin 6 → A}
    {m : Mac} {c : Chart} {eqs : List Sparse}

def Chart.Model (c : Chart) (y : Fin 6 → A) : Prop :=
  ∃ B : PowerBasis ℂ A, B.dim = c.h ∧ y c.a=1 ∧ (1<c.h → y c.b = B.gen)

theorem Chart.Model.dual (hc : c.Model y) (d : ℕ) (x : Fin 6 → ℂ) :
    ∃ f : A →ₗ[ℂ] ℂ, ∀ j < c.h, f (mon y (c.key d j)) = mon x (c.key d j) := by
  obtain ⟨B,hB,ha,hb⟩ := hc
  let v := fun i : Fin B.dim => mon x (c.key d i.val)
  refine ⟨B.basis.constr ℂ v,fun j hj => ?_⟩
  let i : Fin B.dim := ⟨j,by omega⟩
  have he : mon y (c.key d j) = B.basis i := by
    rw [key,mon_mul y (pow_ne_zero _ (key_ne _)) (pow_ne_zero _ (key_ne _)),
      mon_pow y (key_ne _),mon_pow y (key_ne _),mon_key,mon_key,ha,one_pow,one_mul,
      B.basis_eq_pow]
    change y c.b ^ j = B.gen ^ j
    by_cases h : j=0
    · simp [h]
    · rw [hb (by omega)]
  rw [he,B.basis.constr_basis]

theorem Mac.unique (hz : IsPrimitiveRoot z 42) (hc : c.Model y)
    (he : ∀ p ∈ eqs, Pairing z x y p 0 0) (hr : m.check c eqs) :
    ∃ f : A →ₗ[ℂ] ℂ, m.g.diff x y f = 0 := by
  obtain ⟨f,hf⟩ := hc.dual m.deg x
  refine ⟨f,?_⟩
  simp only [check,Bool.and_eq_true,List.all_eq_true] at hr
  apply full_ok hz _ hr.2
  intro p hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  have hok := hr.1 b hb
  rw [matrix,List.mem_append] at hb
  rcases hb with hb|hb
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have hh := Grid.get z x y f ((Bool.and_eq_true _ _ |>.mp hok).1)
    rw [hf j (List.mem_range.mp hj),sub_self] at hh
    exact ⟨hh,fun i => (bound_power _ i).trans (by decide)⟩
  · obtain ⟨⟨q,l⟩,hq,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    simp only [Grid.checked,Bool.and_eq_true,decide_eq_true_eq] at hok
    exact Grid.from_eq (he q (List.of_mem_zip hq).1) hok.1.1 f
      (by simp only [Grid.checked,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨hok.1.2,hok.2⟩)

theorem Mac.imply {p : Sparse} {a : ℂ} {f : A →ₗ[ℂ] ℂ}
    (hx : x ≠ 0) (hd : m.g.diff x y f = 0) (hp : Pairing z x y p a 0)
    (h : m.covers p) : a=0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  apply Grid.vanish hd hp (pow_ne_zero (m.deg-2) (key_ne i)) _
    (List.all_eq_true.mp h i (List.mem_finRange i))
  rw [mon_pow x (key_ne _),mon_key]
  exact pow_ne_zero _ hi

end Hepta.Pack

