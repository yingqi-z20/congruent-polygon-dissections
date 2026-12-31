module

public import Rounding.Walk

/-! Estimates on charged walks. Repeated edges can be cut out as
closed subwalks. Zero-length excursions can be removed from the ends
without changing the cost or the number of charged edges. -/

@[expose] public section

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E}

variable {s : Finset E} {q : Finset V} {x y : V} {p r : List E}

theorem Walk.split (h : G.Walk s x y (p ++ r)) :
    ∃ z, G.Walk s x z p ∧ G.Walk s z y r := by
  induction p generalizing x with
  | nil => exact ⟨x, .nil _, h⟩
  | cons e p ih =>
    rw [List.cons_append] at h
    cases h with
    | cons he hp =>
      obtain ⟨z,hz,hr⟩ := ih hp
      exact ⟨z, .cons he hz, hr⟩

theorem Walk.start_core (h : G.Walk s x y p) (hc : 0 < G.count q p) :
    ∃ a b z, p = a ++ b ∧ G.Walk s z y b ∧ z ∈ q ∧ G.count q a = 0 := by
  induction h with
  | nil => simp at hc
  | @cons e y p he hp ih =>
    by_cases hi : G.inner q e
    · exact ⟨[],e::p,G.src e,rfl,.cons he hp,hi.1,rfl⟩
    · rw [count_cons, ite_eq_right hi, zero_add] at hc
      obtain ⟨a,b,z,rfl,hw,hz,ha⟩ := ih hc
      exact ⟨e :: a,b,z,rfl,hw,hz, by rw [count_cons, ite_eq_right hi, ha]⟩

/-- Stop at the destination of the k-th charged edge. -/
theorem Walk.cut_core (h : G.Walk s x y p) {k : ℕ}
    (hk : 0 < k) (hc : k ≤ G.count q p) :
    ∃ a b z, p = a ++ b ∧ G.Walk s x z a ∧ G.Walk s z y b ∧ z ∈ q ∧ G.count q a = k := by
  induction h generalizing k with
  | nil => simp at hc; omega
  | @cons e y p he hp ih =>
    rw [count_cons] at hc
    by_cases hi : G.inner q e
    · rw [ite_eq_left hi] at hc
      by_cases h1 : k = 1
      · exact ⟨[e],p,G.dst e,rfl,.cons he (.nil _),hp,hi.2,
          by simp [count_cons, hi, h1]⟩
      · obtain ⟨a,b,z,rfl,ha,hb,hz,hm⟩ := ih (k := k-1) (by omega) (by omega)
        exact ⟨e::a,b,z,rfl,.cons he ha,hb,hz,
          by rw [count_cons, ite_eq_left hi, hm]; omega⟩
    · rw [ite_eq_right hi, zero_add] at hc
      obtain ⟨a,b,z,rfl,ha,hb,hz,hm⟩ := ih hk hc
      exact ⟨e::a,b,z,rfl,.cons he ha,hb,hz, by rw [count_cons, ite_eq_right hi, hm, zero_add]⟩

def toll (c : E → ℝ) (p : List E) : ℝ := (p.map c).sum

@[simp] theorem toll_nil (c : E → ℝ) : toll c [] = 0 := rfl

@[simp] theorem toll_cons (c : E → ℝ) (e : E) (p : List E) :
    toll c (e :: p) = c e + toll c p := rfl

@[simp] theorem toll_append (c : E → ℝ) (p r : List E) :
    toll c (p ++ r) = toll c p + toll c r := by
  simp [toll]

private theorem repeated (h : ¬ p.Nodup) :
    ∃ (a b d : List E) (e : E), p = a ++ e :: (b ++ e :: d) := by
  induction p with
  | nil => simp at h
  | cons e p ih =>
    by_cases he : e ∈ p
    · obtain ⟨b,d,rfl⟩ := List.append_of_mem he
      exact ⟨[],b,d,e,rfl⟩
    · obtain ⟨a,b,d,i,rfl⟩ := ih (fun hp => h (List.nodup_cons.mpr ⟨he,hp⟩))
      exact ⟨e::a,b,d,i,rfl⟩


variable {c : E → ℝ} {B : ℝ}

theorem toll_bound (hmem : ∀ e ∈ p, e ∈ s)
    (hc : ∀ e ∈ s, |c e| ≤ B) (hz : ∀ e ∈ s, ¬G.inner q e → c e = 0) :
    |toll c p| ≤ B * (G.count q p : ℝ) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    obtain ⟨he,hp⟩ := List.forall_mem_cons.mp hmem
    rw [toll_cons, count_cons]
    by_cases hi : G.inner q e
    · rw [ite_eq_left hi, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact (abs_add_le ..).trans (add_le_add (hc e he) (ih hp))
    · rw [ite_eq_right hi, zero_add, hz e he hi, zero_add]
      exact ih hp

theorem closed_quadratic (hB : 0 ≤ B)
    (h : ∀ (x : V) (p : List E), G.Walk s x x p → p.Nodup →
      toll c p ≤ B * (G.count q p : ℝ)^2)
    (hp : G.Walk s x x p) :
    toll c p ≤ B * (G.count q p : ℝ)^2 := by
  induction hn : p.length using Nat.strong_induction_on generalizing x p with
  | ind n ih =>
    by_cases hd : p.Nodup
    · exact h x p hp hd
    obtain ⟨a,b,d,e,rfl⟩ := repeated hd
    obtain ⟨u,ha,hr⟩ := hp.split
    cases hr with
    | cons he hrest =>
      obtain ⟨v,hb,hlast⟩ := hrest.split
      cases hlast with
      | cons he' hd =>
        have h₁ : G.Walk s (G.src e) (G.src e) (e::b) := .cons he hb
        have h₂ : G.Walk s x x (a ++ e :: d) := ha.append (.cons he' hd)
        have hlen₁ : (e::b).length < n := by simp at hn ⊢; omega
        have hlen₂ : (a ++ e::d).length < n := by simp at hn ⊢; omega
        have hh := add_le_add (ih _ hlen₁ h₁ rfl) (ih _ hlen₂ h₂ rfl)
        have add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
            B*x^2 + B*y^2 ≤ B*(x+y)^2 := by
          nlinarith [mul_nonneg hB (mul_nonneg hx hy)]
        have ht : toll c (a ++ e :: (b ++ e :: d)) =
            toll c (e::b) + toll c (a ++ e :: d) := by
          simp only [toll_append, toll_cons]; ring
        have hk : G.count q (a ++ e :: (b ++ e :: d)) =
            G.count q (e::b) + G.count q (a ++ e :: d) := by
          simp only [count_append, count_cons]; omega
        rw [ht, hk, Nat.cast_add]
        exact hh.trans (add _ _ (by positivity) (by positivity))

end Rounding.Graph
