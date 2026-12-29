module
public import Hepta.Reject42

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


section
variable {α : Type*} {f : α → Bool} {xs : List α}

def chunk (xs : List α) (f : α → Bool) (i k : ℕ) : Bool := ((xs.drop i).take k).all f
def rest (xs : List α) (f : α → Bool) (i : ℕ) : Bool := (xs.drop i).all f

theorem splice {i k : ℕ} (h : chunk xs f i k) (g : rest xs f (i+k)) : rest xs f i := by
  unfold chunk at h
  unfold rest at *
  rw [← List.drop_drop] at g
  have hh : (((xs.drop i).take k) ++ ((xs.drop i).drop k)).all f := by
    rwa [List.all_append,h,Bool.true_and]
  rwa [List.take_append_drop] at hh

theorem finish (g : rest xs f 0) : xs.all f := by simpa [rest] using g
end

def units (n : ℕ) (rows : List ℕ) (a : ℕ × ℕ) : Bool := unitTest n a.2 (combine rows a.1)

def fits (n : ℕ) (rows inv : List ℕ) := decide (rows.length ≤ 1024) && decide (n ≤ inv.length)

theorem rank_cert {n : ℕ} {rows inv : List ℕ}
    (h : fits n rows inv) (g : inv.zipIdx.all (units n rows)) : full n rows inv := by
  exact (Bool.and_eq_true _ _).mpr ⟨h,g⟩

theorem mac_cert {m : Mac} {c : Chart} {eqs : List Sparse}
    (h : (m.matrix c eqs).all Grid.checked)
    (g : full m.g.n ((m.matrix c eqs).map Grid.Result.p) m.inv) : m.check c eqs :=
  (Bool.and_eq_true _ _).mpr ⟨h,g⟩

theorem assemble {u v : List Term} {c : Curve} {m : Mac}
    (hc : c.check) (hu : u.all (Term.test c)) (hv : v.all (Term.test c))
    (hm : m.check c.chart (u.map Term.bottom))
    (ht : v.all (fun t => m.covers t.bottom)) : Certified u v := by
  refine ⟨m,c,?_⟩
  simp only [proveAll,List.all_append,hc,hu,hv,hm,ht,Bool.and_self]
  
end Hepta.Pack

