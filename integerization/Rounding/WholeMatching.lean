module

public import Rounding.GridBound

/-! The global table realizes arbitrary prescribed integer degrees.
Only the real input needs to be checked for those degrees. -/
@[expose] public section
noncomputable section
namespace Rounding.Coordinates
open Orbit
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B C L k : ℕ} {p : ℕ → Size} {M ε : ℝ}
  {f : E → ℤ} {g : E → ℝ} {t : Labels V E B C} {side : V → Bool}
  (X : Coordinates G d B)

theorem star_sum {α : Type} [AddCommMonoid α] (w : E → α) {r : V} (v : Vert G r) :
    ∑ e ∈ (X.charts r).atlas.star v, w e.val = ∑ e ∈ X.star v.val, w e := by
  change ∑ e ∈ (X.star v.val).subtype (fun a => Connected G r (G.src a)), w e.val = _
  rw [Finset.sum_subtype_eq_sum_filter,Finset.filter_true_of_mem]
  intro a ha
  rcases (X.mem_star _ _).mp ha with he|he
  · rw [he]
    exact v.property
  · exact (show Connected G r (G.dst a) by rw [he]; exact v.property).trans
      (Connected.edge G a).symm

theorem output_demands (plan : Plan d B (max (B*k) (newRadius B d)) M ε L p)
    (ht : Proper G t L) (hf : ∀ e, |f e| ≤ (B:ℤ)) (hg : Interior ε g)
    (hz : G.CircuitSum k M ((fun e => (f e:ℝ))-g)) (hb : G.Bipartite side)
    (n : V → ℕ) (hs : ∀ v, ∑ e ∈ X.star v, g e = (n v:ℝ)) :
    ∀ v, ((X.star v).filter fun e => X.output t L p (lookup d B C L p) f e = 1).card = n v := by
  intro r
  let v : Vert G r := ⟨r,.refl G r⟩
  let F := X.output t L p (lookup d B C L p) f
  have bip : (component G r).Bipartite (fun u => side u.val) := fun a => hb a.val
  have hb' := Bounded.of_int (B := B) (f := fun a : Edge G r => f a.val) (fun a => hf a.val)
  have hr := Atlas.roundFlow_correct (g := fun a => g a.val) plan (X.proper ht r) hb'
    (fun a => hg a.val) (hz.component r)
  have hF : (X.charts r).atlas.Rounded (fun a => (f a.val:ℝ)) (fun a => (F a.val:ℝ)) := by
    unfold F
    rw [X.output_component t plan.fits,Atlas.lookup_eq plan (X.proper ht r) hb' hr]
    exact hr
  have hc : (X.charts r).atlas.Conserved
      ((fun a => (f a.val:ℝ)) - (fun a => g a.val)) :=
    ((hz.component r).localize (X.charts r).atlas).conserved
  have he := hF.demands bip (fun u => n u.val) (fun u =>
    (hc.sum_eq bip u).trans ((X.star_sum g u).trans (hs u.val))) v
  rw [Finset.card_filter] at he ⊢
  exact (X.star_sum (fun e => if F e = 1 then 1 else (0:ℕ)) v).symm.trans
    (by simpa only [Int.cast_eq_one] using he)

theorem output_perfect (plan : Plan d B (max (B*k) (newRadius B d)) M ε L p)
    (ht : Proper G t L) (hf : ∀ e, |f e| ≤ (B:ℤ)) (hg : Interior ε g)
    (hz : G.CircuitSum k M ((fun e => (f e:ℝ))-g)) (hb : G.Bipartite side)
    (hs : ∀ v, ∑ e ∈ X.star v, g e = 1) :
    G.Perfect (fun e => X.output t L p (lookup d B C L p) f e = 1) := by
  intro v
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp
    (X.output_demands plan ht hf hg hz hb (fun _ => 1) (by simpa using hs) v)
  have iff_eq (a : E) : G.Incident v a ∧ X.output t L p (lookup d B C L p) f a = 1 ↔ a = e := by
    have hm := Finset.ext_iff.mp he a
    simpa only [Finset.mem_filter,X.mem_star,Graph.Incident,Finset.mem_singleton] using hm
  exact ⟨e,(iff_eq e).mpr rfl,fun a h => (iff_eq a).mp h⟩

theorem exists_perfect (hd : 2 ≤ d) (hε : 0 < ε)
    (hf : ∀ e, |f e| ≤ (B:ℤ)) (hg : Interior ε g)
    (hz : G.CircuitSum k M ((fun e => (f e:ℝ))-g)) (hb : G.Bipartite side)
    (hs : ∀ v, ∑ e ∈ X.star v, g e = 1) : ∃ m, G.Perfect m := by
  obtain ⟨L,p,h⟩ := plan_exists hd X.pos M hε (le_max_right (B*k) (newRadius B d))
  obtain ⟨t,ht⟩ := X.exists_labels L
  exact ⟨_,X.output_perfect h ht hf hg hz hb hs⟩

end Rounding.Coordinates
