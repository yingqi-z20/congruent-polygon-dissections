module

public import Poly.SectorState

@[expose] public section

/-! Exact intersections for the area equations in section 5.1.
The three integers are a positive common denominator n, a = nα and
s = 2nr. No divisions occur in the finite tests. -/

namespace Poly.Lift.Restrict

abbrev Cross := ℕ × ℕ × ℕ

def cross (p q : ℕ × ℕ) : Cross :=
  let n := p.1 + q.2 - (p.2 + q.1)
  let a := q.2 - p.2
  (n,a,(n-a)*p.2+a*p.1)

def admissible (K : Kind) (c : Cross) : Bool :=
  let n := c.1
  let a := c.2.1
  let s := c.2.2
  decide (0 < n ∧ 0 < a ∧ 2*a ≤ n ∧ 2*n < s ∧ s < 4*n ∧ s ≠ 3*n ∧ 3*s ≠ 10*n ∧
    (K = .A → ∃ i : Fin 2, ∃ j : Fin 8, 2*n*i.val + s*(j.val+1) = 4*n + 2*n*(j.val+1)))

def belongs (c : Cross) (p : ℕ × ℕ) : Bool :=
  decide ((c.1-c.2.1)*p.2+c.2.1*p.1 = c.2.2)

variable {K : Kind} {D : Field} {r α : ℝ} {p q : ℕ × ℕ}

private theorem ordered_lines (hp : Parameter D r α) :
    ∃ i j, (line (D i) (D (i+1))).2 < (line (D j) (D (j+1))).2 := by
  obtain ⟨i,j,hij⟩ := hp.diff
  let p := line (D i) (D (i+1))
  let q := line (D j) (D (j+1))
  have e : p.2 ≠ q.2 := by
    intro he
    have ep : areaEq r α p := hp.eqn i
    have eq : areaEq r α q := hp.eqn j
    unfold areaEq at ep eq
    rw [he] at ep
    apply hij
    refine Prod.ext ?_ he
    have hd := mul_left_cancel₀ hp.pos.ne' (add_left_cancel (ep.trans eq.symm))
    exact Nat.cast_injective (R := ℝ) (sub_left_inj.mp hd)
  rcases lt_or_gt_of_ne e with h|h
  · exact ⟨i,j,h⟩
  · exact ⟨j,i,h⟩

private theorem cross_data (hp : Parameter D r α)
    (e : areaEq r α p) (f : areaEq r α q) (h : p.2 < q.2) :
    0 < (cross p q).1 ∧ ((cross p q).2.1:ℝ) = α*(cross p q).1 := by
  have ht : (p.2:ℝ) < q.2 := by exact_mod_cast h
  have he : (q.2:ℝ) - p.2 = α * (p.1 + q.2 - (p.2 + q.1 : ℝ)) := by
    unfold areaEq at e f
    linear_combination f - e
  have hd := pos_of_mul_pos_right (he ▸ sub_pos.mpr ht) hp.pos.le
  have hd' : p.2+q.1 < p.1+q.2 := by exact_mod_cast sub_pos.mp hd
  refine ⟨Nat.sub_pos_of_lt hd',?_⟩
  simp only [cross,Nat.cast_sub h.le,Nat.cast_sub hd'.le,Nat.cast_add]
  exact he

private theorem line_data {n a : ℕ} (ha : a ≤ n) (he : (a:ℝ) = α*n)
    (h : areaEq r α p) : (((n-a)*p.2+a*p.1:ℕ):ℝ) = 2*r*n := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,he]
  unfold areaEq at h
  linear_combination (n:ℝ)*h

private theorem arithmetic (hp : Parameter D r α) (he : Extra K r)
    {n a s : ℕ} (hn : 0 < n) (ha : (a:ℝ) = α*n) (hs : (s:ℝ) = 2*r*n) :
    admissible K (n,a,s) = true := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold admissible
  apply decide_eq_true
  refine ⟨hn,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Nat.cast_pos.mp (ha.symm ▸ mul_pos hp.pos hn')
  · have h : (2:ℝ)*a ≤ n := by linarith [mul_le_mul_of_nonneg_right hp.half hn'.le]
    exact_mod_cast h
  · have h : (2:ℝ)*n < s := by linarith [mul_lt_mul_of_pos_right hp.lo hn']
    exact_mod_cast h
  · have h : (s:ℝ) < 4*n := by linarith [mul_lt_mul_of_pos_right hp.hi hn']
    exact_mod_cast h
  · intro e
    apply hp.ne3
    apply mul_right_cancel₀ hn'.ne'
    rw [← hs]
    exact_mod_cast e
  · intro e
    apply hp.ne5
    apply mul_right_cancel₀ hn'.ne'
    have h : (3:ℝ)*s = 10*n := by exact_mod_cast e
    linarith
  · intro hk
    obtain ⟨i,j,hi,hj,hj',e⟩ := he hk
    refine ⟨⟨i,by omega⟩,⟨j-1,by omega⟩,?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hj]
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [hs]
    linear_combination 2*(n:ℝ)*e

theorem cross_exists (hp : Parameter D r α) (he : Extra K r) :
    ∃ i j : ℕ,
      let c := cross (line (D i) (D (i+1))) (line (D j) (D (j+1)))
      admissible K c = true ∧ ∀ k, belongs c (line (D k) (D (k+1))) = true := by
  obtain ⟨i,j,hij⟩ := ordered_lines hp
  refine ⟨i,j,?_⟩
  let c := cross (line (D i) (D (i+1))) (line (D j) (D (j+1)))
  obtain ⟨hn,ha⟩ : 0 < c.1 ∧ (c.2.1:ℝ) = α*c.1 :=
    cross_data hp (hp.eqn i) (hp.eqn j) hij
  have han : c.2.1 ≤ c.1 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [ha]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [hp.half])
  have hs : (c.2.2:ℝ) = 2*r*c.1 := line_data han ha (hp.eqn i)
  refine ⟨arithmetic hp he hn ha hs,fun k => ?_⟩
  apply decide_eq_true
  exact Nat.cast_injective (R := ℝ) ((line_data han ha (hp.eqn k)).trans hs.symm)

end Poly.Lift.Restrict
