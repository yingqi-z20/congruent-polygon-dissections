module

public import Rounding.MetricLink
public import Rounding.Trip

/-! A bounded walk inside a specified lattice cube. The support is the
full list of traversed edges, including cancelled and reversed steps. -/

@[expose] public section
noncomputable section
namespace Rounding.Graph
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B : ℕ} {x y u : V} {p : List (E × Bool)}

/-- A link to either endpoint of every traversed edge is no longer
than the whole walk. Both orientations are covered. -/
theorem Trip.endpoints_link (hp : G.Trip x y p) {e : E} (he : e ∈ traceSet p) :
    G.Link x (G.src e) p.length ∧ G.Link x (G.dst e) p.length := by
  induction hp with
  | nil => simp [traceSet] at he
  | forward a _ ih =>
    rw [trace_cons,Finset.mem_insert] at he
    rw [List.length_cons,add_comm]
    rcases he with rfl|he
    · exact ⟨Link.refl ..,(Link.edge _).mono (Nat.le_add_right ..)⟩
    · exact ⟨(Link.edge a).trans (ih he).1,(Link.edge a).trans (ih he).2⟩
  | reverse a _ ih =>
    rw [trace_cons,Finset.mem_insert] at he
    rw [List.length_cons,add_comm]
    rcases he with rfl|he
    · exact ⟨(Link.edge_rev _).mono (Nat.le_add_right ..),Link.refl ..⟩
    · exact ⟨(Link.edge_rev a).trans (ih he).1,(Link.edge_rev a).trans (ih he).2⟩

def BoxTrip (G : Graph V E) (π : V → Grid d) (z : Grid d) (r n : ℕ) (x y : V) : Prop :=
  ∃ p, G.Trip x y p ∧ p.length ≤ n ∧
    ∀ e ∈ traceSet p, π (G.src e) ∈ box z r ∧ π (G.dst e) ∈ box z r

variable {π : V → Grid d} {z w : Grid d} {r s m n : ℕ}

theorem BoxTrip.append (h : G.BoxTrip π z r m x u) (h' : G.BoxTrip π z r n u y) :
    G.BoxTrip π z r (m+n) x y := by
  obtain ⟨p,hp,lp,sp⟩ := h
  obtain ⟨q,hq,lq,sq⟩ := h'
  refine ⟨p ++ q,hp.append hq,by rw [List.length_append]; exact Nat.add_le_add lp lq,?_⟩
  intro e he
  rw [trace_append, Finset.mem_union] at he
  exact he.elim (sp e) (sq e)

theorem BoxTrip.thicken (h : G.BoxTrip π w s n x y) (hw : w ∈ box z r) :
    G.BoxTrip π z (r+s) n x y := by
  have hi : box w s ⊆ box z (r+s) := by
    intro v hv
    apply mem_box.mpr
    intro i
    have hx := mem_box.mp hw i
    have hy := mem_box.mp hv i
    have hz := abs_sub_le (v i) (w i) (z i)
    omega
  obtain ⟨p,hp,lp,sp⟩ := h
  exact ⟨p,hp,lp,fun e he => ⟨hi (sp e he).1,hi (sp e he).2⟩⟩

theorem Link.box_trip (h : G.Link x y n) (π : V → Grid d)
    (he : ∀ e, π (G.dst e) ∈ box (π (G.src e)) B) :
    G.BoxTrip π (π x) (B*n) n x y := by
  obtain ⟨p,hp,hl⟩ := h.trip
  refine ⟨p,hp,hl,?_⟩
  intro e hmem
  obtain ⟨ha,hb⟩ := hp.endpoints_link hmem
  exact ⟨(ha.mono hl).grid_bound π he,(hb.mono hl).grid_bound π he⟩

end Rounding.Graph
