module

public import Poly.OctRankData

@[expose] public section

/-! Products of signed steps act on the dual of the word algebra.
A product is evaluated by choosing either 1 or a nonconstant term at
each letter, and concatenating the chosen words in order. -/

namespace Poly.HexStrip.Rows.Oct

variable {α β : Type}

def act (R : α → List W) (p : List α) (h : W → F) : F :=
  match p with
  | [] => h []
  | c :: p => act R p h +
      ((R c).map (fun u => act R p (fun v => h (u ++ v)))).sum

def Bound (n : ℕ) (h : W → F) : Prop := ∀ x, n < x.length → h x = 0

theorem act_add (R : α → List W) (p : List α) (h g : W → F) :
    act R p (fun x => h x + g x) = act R p h + act R p g := by
  induction p generalizing h g with
  | nil => rfl
  | cons c p ih =>
    simp only [act, ih, List.sum_map_add]
    abel

theorem act_append (R : α → List W) (p q : List α) (h : W → F) :
    act R (p ++ q) h = act R p (fun u => act R q (fun v => h (u ++ v))) := by
  induction p generalizing h with
  | nil => simp [act]
  | cons c p ih =>
    simp only [List.cons_append, act, ih, List.append_assoc]

theorem act_map (R : α → List W) (g : β → α) (p : List β) (h : W → F) :
    act R (p.map g) h = act (fun c => R (g c)) p h := by
  induction p generalizing h with
  | nil => rfl
  | cons c p ih => simp only [List.map_cons, act, ih]

theorem act_zero (R : α → List W) (p : List α) (h : W → F) (e : ∀ x, h x = 0) :
    act R p h = 0 := by
  induction p generalizing h with
  | nil => exact e []
  | cons c p ih =>
    rw [act, ih _ e, zero_add]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact ih _ (fun v => e (u ++ v))

theorem powers_mem (s : Signed) (x : W) (hx : x ∈ powers s) :
    x ≠ [] ∧ x.reverse = x := by
  rcases s with ⟨j,t⟩
  cases t <;> simp [powers] at hx
  · subst x
    simp
  · rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp

theorem act_delta (p : List Signed) (h : W → F) (e : ∀ x, x ≠ [] → h x = 0) :
    act powers p h = h [] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [act, ih]
    suffices ((powers c).map (fun u => act powers p (fun v => h (u ++ v)))).sum = 0 by
      rw [this, add_zero]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact act_zero _ _ _ (fun v => e _ (by simp [(powers_mem c u hu).1]))

private theorem act_sum (R : α → List W) (p : List α) (l : List β) (g : β → W → F) :
    act R p (fun x => (l.map (fun j => g j x)).sum) =
      (l.map (fun j => act R p (g j))).sum := by
  induction l with
  | nil => exact act_zero _ _ _ (fun _ => rfl)
  | cons c l ih => simp only [List.map_cons, List.sum_cons, act_add, ih]

theorem act_reverse (i : Dir) (f : Bool) (w : W) (h : W → F) :
    act (rule i f) w.reverse h = act (rule i f) w (fun x => h x.reverse) := by
  induction w generalizing h with
  | nil => rfl
  | cons c w ih =>
    rw [List.reverse_cons, act_append, ih, act]
    simp only [act, List.append_nil, List.reverse_append, act_add]
    rw [act_sum]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    rw [(powers_mem _ _ hu).2]

theorem act_comm (R : α → List W) (S : β → List W)
    (p : List α) (q : List β) (g : W → W → F) :
    act R p (fun x => act S q (g x)) =
      act S q (fun y => act R p (fun x => g x y)) := by
  induction p generalizing g with
  | nil => rfl
  | cons c p ih =>
    simp only [act, act_add, act_sum, ih]

end Poly.HexStrip.Rows.Oct
