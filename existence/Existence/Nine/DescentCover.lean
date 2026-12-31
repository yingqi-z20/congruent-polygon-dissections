module

public import Existence.Nine.Ring
public import Poly.WindingConvex

/-! The dyadic subdivision for the nonagon descent. Work in one fundamental
triangle and subdivide only the corner at the origin. A common denominator
of 144 suffices even at depth three. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Descent
open Poly.Winding Complex

def InTri (a b c x : ℂ) : Prop :=
  ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r + s + t = 1 ∧
    x = (r : ℂ) * a + (s : ℂ) * b + (t : ℂ) * c

theorem of_tri {a b c x : ℂ} (hx : x ∈ tri a b c) : InTri a b c x := by
  have h : Convex ℝ {x | InTri a b c x} := by
    rintro x ⟨r,s,t,hr,hs,ht,hu,rfl⟩ y ⟨i,j,k,hi,hj,hk,hv,rfl⟩ p q hp hq hpq
    refine ⟨p*r+q*i,p*s+q*j,p*t+q*k,by positivity,by positivity,by positivity,?_,?_⟩
    · linear_combination p * hu + q * hv + hpq
    · simp only [Complex.real_smul]
      push_cast
      ring
  have hs : ({a,b,c} : Set ℂ) ⊆ {x | InTri a b c x} := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl
    · exact ⟨1,0,0,by norm_num⟩
    · exact ⟨0,1,0,by norm_num⟩
    · exact ⟨0,0,1,by norm_num⟩
  exact convexHull_min hs h hx

theorem quarters {a b c x : ℂ} (hx : InTri a b c x) :
    InTri a ((a+b)/2) ((c+a)/2) x ∨
    InTri b ((b+c)/2) ((a+b)/2) x ∨
    InTri c ((c+a)/2) ((b+c)/2) x ∨
    InTri ((a+b)/2) ((b+c)/2) ((c+a)/2) x := by
  obtain ⟨r,s,t,hr,hs,ht,h,rfl⟩ := hx
  by_cases ha : s+t ≤ r
  · left
    refine ⟨r-s-t, 2*s, 2*t, by linarith, by positivity, by positivity, by linarith, ?_⟩
    push_cast
    ring
  right
  by_cases hb : t+r ≤ s
  · left
    refine ⟨s-t-r, 2*t, 2*r, by linarith, by positivity, by positivity, by linarith, ?_⟩
    push_cast
    ring
  right
  by_cases hc : r+s ≤ t
  · left
    refine ⟨t-r-s, 2*r, 2*s, by linarith, by positivity, by positivity, by linarith, ?_⟩
    push_cast
    ring
  right
  refine ⟨r+s-t, s+t-r, t+r-s, by linarith, by linarith, by linarith, by linarith, ?_⟩
  push_cast
  ring

def pt (z : Z6) : ℂ := z.eval / 144

end Existence.Nine.Descent
end

namespace Existence.Nine.Descent

def aX (j : ℕ) : Z6 := Z6.smul (18*j) Z6.one
def aY (j : ℕ) : Z6 := Z6.smul (9*j) (Z6.add Z6.one (Z6.rot 1 Z6.one))
def aZ (j : ℕ) : Z6 := Z6.add (aX j) (aY j)

theorem xpoint (j : ℕ) : pt (aX j) = (j : ℂ) / 8 := by
  simp [pt, aX]
  ring

theorem ypoint (j : ℕ) : pt (aY j) = (j : ℂ) * ((1+U)/2) / 8 := by
  simp [pt, aY]
  ring

theorem zpoint (j : ℕ) : pt (aZ j) = pt (aX j) + pt (aY j) := by
  simp only [pt, aZ, Z6.eval_add]
  ring

theorem combine {j : ℕ} {Q : ℂ → Prop}
    (h0 : ∀ x, InTri 0 (pt (aX j)) (pt (aY j)) x → Q x)
    (h1 : ∀ x, InTri (pt (aX (2*j))) (pt (aZ j)) (pt (aX j)) x → Q x)
    (h2 : ∀ x, InTri (pt (aY (2*j))) (pt (aY j)) (pt (aZ j)) x → Q x)
    (h3 : ∀ x, InTri (pt (aX j)) (pt (aZ j)) (pt (aY j)) x → Q x) :
    ∀ x, InTri 0 (pt (aX (2*j))) (pt (aY (2*j))) x → Q x := by
  intro x hx
  have h := quarters hx
  have e1 : (0 + pt (aX (2*j))) / 2 = pt (aX j) := by
    rw [xpoint,xpoint]
    push_cast
    ring
  have e2 : (pt (aY (2*j)) + 0) / 2 = pt (aY j) := by
    rw [ypoint,ypoint]
    push_cast
    ring
  have e3 : (pt (aX (2*j)) + pt (aY (2*j))) / 2 = pt (aZ j) := by
    rw [zpoint]
    linear_combination e1 + e2
  rw [e1,e2,e3] at h
  exact h.elim (h0 x) (fun h => h.elim (h1 x) (fun h => h.elim (h2 x) (h3 x)))

theorem core (x : ℂ) (hx : InTri 0 (pt (aX 1)) (pt (aY 1)) x) : ‖x‖ ≤ 3/20 := by
  obtain ⟨r,s,t,hr,hs,ht,h,rfl⟩ := hx
  have hY : ‖pt (aY 1)‖ ≤ 1 / 8 := by
    rw [ypoint]
    have hb := norm_add_le (1:ℂ) U
    rw [norm_one,norm_U] at hb
    norm_num [norm_div]
    linarith
  have hX : ‖pt (aX 1)‖ = 1 / 8 := by norm_num [xpoint, norm_div]
  rw [mul_zero, zero_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hs,
      Real.norm_of_nonneg ht,hX]
  linarith [mul_le_mul_of_nonneg_left hY ht]

end Existence.Nine.Descent
