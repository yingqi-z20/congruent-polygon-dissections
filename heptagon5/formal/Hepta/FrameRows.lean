module
public import Hepta.Frame
public import Hepta.Pieces

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


namespace Frame

abbrev Index := ℕ × ℕ × ℕ × Bool

def key (b : Frame) (j : Index) := (variableKey b.a)^j.1 * (variableKey b.b)^j.2.1 *
  (variableKey b.c)^j.2.2.1 * if j.2.2.2 then variableKey b.d else 1

def matrix (b : Frame) (keys : List Index) (m : Mac) (eqs : List Sparse) : List Grid.Result :=
  (keys.map fun j =>
    let w := b.key j
    ⟨base^(m.g.index w),1,m.g.found w⟩) ++
  ((eqs.zip m.lifts).flatMap fun r => r.2.map fun w =>
    let a := m.g.emit w r.1
    ⟨a.p,a.size,decide (w≠0) && a.ok⟩)

def rankOK (b : Frame) (keys : List Index) (m : Mac) (eqs : List Sparse) :=
  let r := b.matrix keys m eqs
  r.all Grid.checked && full m.g.n (r.map Grid.Result.p) m.inv

variable {b : Frame} {m : Mac} {keys : List Index} {eqs : List Sparse}
    {A : Type} [CommRing A] [Algebra ℂ A] {z : ℂ} {x : Fin 6 → ℂ} {y : Fin 6 → A}

theorem equalOn (f : A →ₗ[ℂ] ℂ) (hf : f 1 = 1)
    (ha : y b.a = algebraMap ℂ A (x b.a)) (hb : y b.b = algebraMap ℂ A (x b.b))
    (hc : y b.c = algebraMap ℂ A (x b.c)) (hd : f (y b.d) = x b.d)
    (j : Index) : f (mon y (b.key j)) = mon x (b.key j) := by
  have h : (if j.2.2.2 then variableKey b.d else 1) ≠ 0 := by
    split
    · exact key_ne _
    · exact one_ne_zero
  have hn (i : Fin 6) (k : ℕ) := pow_ne_zero k (key_ne i)
  have he (R : Type) [CommMonoid R] (v : Fin 6 → R) :
      mon v (b.key j) = v b.a ^ j.1 * v b.b ^ j.2.1 * v b.c ^ j.2.2.1 *
        (if j.2.2.2 then v b.d else 1) := by
    rw [key,mon_mul v (mul_ne_zero (mul_ne_zero (hn _ _) (hn _ _)) (hn _ _)) h,
        mon_mul v (mul_ne_zero (hn _ _) (hn _ _)) (hn _ _),mon_mul v (hn _ _) (hn _ _),
        mon_pow v (key_ne _),mon_pow v (key_ne _),mon_pow v (key_ne _)]
    split <;> simp
  rw [he _ y,he _ x,ha,hb,hc,← map_pow,← map_pow,← map_pow,← map_mul,← map_mul,
    scalar_product]
  split <;> simp [hf,hd]

theorem rank_cert (h : (b.matrix keys m eqs).all Grid.checked)
    (g : full m.g.n ((b.matrix keys m eqs).map Grid.Result.p) m.inv) :
    b.rankOK keys m eqs := (Bool.and_eq_true _ _).mpr ⟨h,g⟩

theorem unique (hz : IsPrimitiveRoot z 42) {f : A →ₗ[ℂ] ℂ}
    (hf : ∀ j, f (mon y (b.key j)) = mon x (b.key j))
    (he : ∀ p ∈ eqs, Pairing z x y p 0 0) (hr : b.rankOK keys m eqs) :
    m.g.diff x y f = 0 := by
  simp only [rankOK,Bool.and_eq_true,List.all_eq_true] at hr
  apply full_ok hz _ hr.2
  intro p hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  have hok := hr.1 b hb
  rw [matrix,List.mem_append] at hb
  rcases hb with hb|hb
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    have hh := Grid.get z x y f ((Bool.and_eq_true _ _ |>.mp hok).1)
    rw [hf j,sub_self] at hh
    exact ⟨hh,fun i => (bound_power _ i).trans (by decide)⟩
  · obtain ⟨⟨q,l⟩,hq,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    simp only [Grid.checked,Bool.and_eq_true,decide_eq_true_eq] at hok
    exact Grid.from_eq (he q (List.of_mem_zip hq).1) hok.1.1 f
      (by simp only [Grid.checked,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨hok.1.2,hok.2⟩)


theorem imply (hz : IsPrimitiveRoot z 42) (hx : x ≠ 0) {u v : List Term}
    (hc : b.check) (hs : u.all b.test) (ht : v.all b.test)
    (hr : b.rankOK keys m (u.map Term.bottom))
    (hv : v.all (fun t => m.covers t.bottom)) (hu : Valid z x u) : Valid z x v := by
  obtain ⟨A,a,d,y,f,hf,ha,hb,hc,hd,hl⟩ := build hc hz x
  have he : ∀ p ∈ u.map Term.bottom, Pairing z x y p 0 0 := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    have h := hl t (List.all_eq_true.mp hs t ht)
    rwa [hu t ht] at h
  have h := unique hz (equalOn f hf ha hb hc hd) he hr
  exact fun t ht' => Mac.imply hx h (hl t (List.all_eq_true.mp ht t ht'))
    (List.all_eq_true.mp hv t ht')

end Frame
end Hepta.Pack

