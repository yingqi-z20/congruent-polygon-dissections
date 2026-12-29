module
public import Hepta.PackedPair

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

set_option maxHeartbeats 2000000

variable {s : ℕ} {u : Segment} {g : List Sign} {ρ : ℂ}

theorem quick_ok (hc : Compass ρ) (hg : ∀ a ∈ g, a.z.r.valid) {z : Atom} (hz : z.r.valid)
    {k : Shot} (h : quick u g z k) : k.check u g z := by
  cases k with
  | keep i => exact h
  | ray w =>
    simp only [quick] at h
    rw [Shot.check]
    exact check_ok (.cons (pack_ok hc u hz) (bounds_ok hc u hg)) h

theorem hits_ok (hc : Compass ρ) (hg : ∀ a ∈ g, a.z.r.valid)
    {zs : List Atom} (hz : ∀ z ∈ zs, z.r.valid) {ws : List Shot} (h : hitsP u g zs ws) :
    hits u g zs ws := by
  induction zs generalizing ws with
  | nil => simp [hits]
  | cons z zs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [hitsP,Bool.and_eq_true] at h
      rw [hits,Bool.and_eq_true]
      exact ⟨quick_ok hc hg (hz _ (List.mem_cons_self ..)) h.1,
        ih (fun a ha => hz a (List.mem_cons_of_mem _ ha)) h.2⟩

theorem tree_ok (hc : Compass ρ) (hg : ∀ a ∈ g, a.z.r.valid) {b : Tree s}
    (h : tree b u g) : b.check u g := by
  induction b generalizing u g with
  | endRay w =>
    rw [Tree.check]
    rw [tree] at h
    exact check_ok (bounds_ok hc u hg) h
  | endClause c ws =>
    rw [tree] at h
    rw [Tree.check]
    exact hits_ok hc hg c.legal h
  | bisect l r hl hr =>
    rw [tree,Bool.and_eq_true] at h
    rw [Tree.check,Bool.and_eq_true]
    exact ⟨hl hg h.1,hr hg h.2⟩
  | fork z a b ha hb =>
    rw [tree,Bool.and_eq_true] at h
    rw [Tree.check,Bool.and_eq_true]
    have valid (i : Bool) : ∀ x ∈ (⟨z.z,i⟩:Sign)::g, x.z.r.valid := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h'
      · exact z.legal
      exact hg x h'
    exact ⟨ha (valid false) h.1,hb (valid true) h.2⟩

/-- A packed computation suffices for exactly the same geometric proposition. -/
theorem sound (b : Tree s) (h : tree b u g) : Closed s u g := by
  intro L F ρ t x f hx hg
  exact Tree.sound b (tree_ok f.h (fun a ha => (hg a ha).1) h) f hx hg

end Hepta.Offset.Dual.Packed
