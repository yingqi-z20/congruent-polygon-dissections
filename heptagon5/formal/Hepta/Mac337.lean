module
public import Hepta.Sparse337
public import Hepta.KeyGrids

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Pack (Grid base Bounded bound_power mon mon_mul variableKey mon_pow mon_key key_ne)
open Pack.Grid (Result checked)
variable {z a : ℂ} {x : Fin 6 → ℂ} {p : Sparse} {g : Grid} {w : ℕ}

noncomputable def features (g : Grid) (x : Fin 6 → ℂ) (i : Fin g.n) := mon x (g.code i.val)

def emit (g : Grid) (w : ℕ) : Sparse → Result
  | [] => ⟨0,0,true⟩
  | (k,u)::p =>
    let r := emit g w p
    let c := u%337
    ⟨c*base^(g.index (w*k)) + r.p,c+r.size,g.found (w*k) && r.ok⟩

theorem lookup (z : ℂ) (x : Fin 6 → ℂ) (h : g.found w) :
    Row z (features g x) (base^(g.index w)) (mon x w) := by
  simp only [Grid.found,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hh := Row.unit z (features g x) ⟨g.index w,h.1⟩
  simpa only [features,h.2] using hh

theorem emit_ok (hp : Eval z x p a) (hw : w≠0)
    (ho : (emit g w p).ok) (hs : (emit g w p).size ≤ 65535) :
    Row z (features g x) (emit g w p).p (mon x w*a) ∧
      Bounded (emit g w p).p (emit g w p).size := by
  induction hp with
  | nil =>
    simp only [mul_zero,emit]
    exact ⟨Row.zero z _,by simp [Bounded,Pack.atPos]⟩
  | @step k u c a p hk hc hp ih =>
    simp only [emit,Bool.and_eq_true] at ho hs ⊢
    obtain ⟨h₁,h₂⟩ := ih ho.2 (by omega)
    have h₃ : Red z c (↑(u%337)) := by rw [ZMod.natCast_mod]; exact hc
    have hm : u%337*1 < base := by rw [mul_one]; unfold base; omega
    have ha : u%337*1+(emit g w p).size < base := by rw [mul_one]; exact hs.trans_lt (by decide)
    have h₄ := bound_power (g.index (w*k))
    refine ⟨?_,by simpa only [mul_one] using (h₄.times hm).plus h₂ ha⟩
    have hr := ((lookup z x ho.1).mul h₃ h₄ hm).add h₁ (h₄.times hm) h₂ ha
    convert hr using 1
    rw [mon_mul x hw hk]
    ring

structure Table where
  grid : Grid
  degree : ℕ
  lifts : List (List ℕ)
  inv : List ℕ

namespace Table
def rows (T : Table) (eqs : List Sparse) : List Result :=
  (eqs.zip T.lifts).flatMap fun r => r.2.map fun w =>
    let a := emit T.grid w r.1
    ⟨a.p,a.size,decide (w≠0) && a.ok⟩

def test (T : Table) (eqs : List Sparse) : Bool :=
  let r := T.rows eqs
  (List.finRange 6).all (fun i => T.grid.found ((variableKey i)^T.degree)) &&
    r.all checked && full T.grid.n (r.map Result.p) T.inv

theorem sound {T : Table} {eqs : List Sparse} (hz : IsPrimitiveRoot z 84)
    (he : ∀ p ∈ eqs, Eval z x p 0) (ht : T.test eqs) : x=0 := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at ht
  have hf : features T.grid x = 0 := by
    apply full_ok hz _ ht.2
    intro p hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    have hok := ht.1.2 b hb
    obtain ⟨⟨q,l⟩,hq,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    simp only [Grid.checked,Bool.and_eq_true,decide_eq_true_eq] at hok
    obtain ⟨hr,hb⟩ := emit_ok (he q (List.of_mem_zip hq).1) hok.1.1 hok.1.2 hok.2
    exact ⟨by simpa using hr,fun i => (hb i).trans hok.2⟩
  funext i
  have hk := ht.1.1 i (List.mem_finRange i)
  simp only [Grid.found,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hk
  have hv := congrFun hf ⟨_,hk.1⟩
  simp only [features,hk.2,mon_pow x (key_ne _),mon_key,Pi.zero_apply] at hv
  exact by_contra fun hn => pow_ne_zero T.degree hn hv

end Table
end Hepta.Q84

