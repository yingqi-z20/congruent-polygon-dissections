module

public import Rounding.LatticeBasic

@[expose] public section

/-! Finite fibres and uniform integer-grid charts for all components at once. -/

noncomputable section
namespace Rounding.Lattice
open scoped Classical

variable {Γ : AddSubgroup ℂ} {d Q B : ℕ} {P : Γ →+ Grid d}
    {R : ℝ} {D : Finset Γ} {K : Γ → ℕ} {V E : Type} {G : Graph V E}

namespace Component
variable (S : Component G P Q R D K)

theorem onto (hp : Function.Surjective P) : Function.Surjective (P ∘ S.x) := by
  intro z
  obtain ⟨a,rfl⟩ := hp z
  obtain ⟨v,hv⟩ := S.cover a
  rw [map_sub,sub_eq_zero] at hv
  exact ⟨v,hv.symm⟩

/-- Representatives serve only to bound the extent of the fibre enumeration. -/
def base (hp : Function.Surjective P) (z : Grid d) : V := (S.onto hp z).choose

theorem base_spec (hp : Function.Surjective P) (z : Grid d) : P (S.x (S.base hp z)) = z :=
  (S.onto hp z).choose_spec

def fiber (hp : Function.Surjective P) (hd : Discrete P) (z : Grid d) : Finset V :=
  (hd R).toFinset.biUnion fun a => S.same (a + S.x (S.base hp z))

theorem mem_fiber (hp : Function.Surjective P) (hd : Discrete P) (z : Grid d) (v : V) :
    v ∈ S.fiber hp hd z ↔ P (S.x v) = z := by
  rw [fiber,Finset.mem_biUnion]
  constructor
  · rintro ⟨a,ha,hv⟩
    have hk : P a = 0 := ((hd R).mem_toFinset.mp ha).1
    rw [(S.mem_same _ _).mp hv,map_add,hk,zero_add,S.base_spec]
  · intro h
    refine ⟨S.x v - S.x (S.base hp z), (hd R).mem_toFinset.mpr ⟨?_, S.width _ _⟩, ?_⟩
    · rw [map_sub,h,S.base_spec,sub_self]
    · rw [S.mem_same,sub_add_cancel]

theorem fiber_card (hp : Function.Surjective P) (hd : Discrete P) (z : Grid d) :
    (S.fiber hp hd z).card ≤ (hd R).toFinset.card * Q := by
  unfold fiber
  refine Finset.card_biUnion_le.trans ?_
  simpa only [smul_eq_mul] using (hd R).toFinset.sum_le_card_nsmul
    (fun a => (S.same (a + S.x (S.base hp z))).card) Q (fun a _ => S.count _)

theorem mem_moves_iff (hd : Discrete P) (v w : V) (m : ℕ) :
    S.x w - S.x v ∈ moves P hd R m ↔ P (S.x w) ∈ box (P (S.x v)) m := by
  simp only [mem_moves,map_sub,mem_box,Pi.sub_apply,Pi.zero_apply,sub_zero,
    and_iff_left (S.width v w)]

/-- A finite projected box has a uniform route bound even before surjectivity
is used to produce the chart. -/
theorem route_bound (hd : Discrete P) (v w : V) (m : ℕ)
    (h : P (S.x w) ∈ box (P (S.x v)) m) :
    G.Link v w ((moves P hd R m).sup K) :=
  (S.route v w).mono (Finset.le_sup ((S.mem_moves_iff hd v w m).mpr h))

def chart (hp : Function.Surjective P) (hd : Discrete P)
    (hB : bound P hd Q R D K ≤ B) : Chart G d B where
  pos := by unfold bound at hB; omega
  π := P ∘ S.x
  onto := S.onto hp
  span e := by
    apply mem_box.mpr
    intro i
    have h := le_span (P := P) (S.step e) i
    rw [map_sub,Pi.sub_apply] at h
    exact h.trans (Int.ofNat_le.mpr (by unfold bound at hB; omega))
  short v w h := (S.route_bound hd v w 1 h).mono (by unfold bound at hB; omega)
  fiber := S.fiber hp hd
  mem_fiber := S.mem_fiber hp hd
  fiber_card z := (S.fiber_card hp hd z).trans (by unfold bound at hB; omega)
  star := S.star
  mem_star := S.mem_star
  degree v := (S.degree v).trans ((le_bound P hd Q R D K).trans hB)

theorem box_link (hp : Function.Surjective P) (hd : Discrete P)
    (hB : bound P hd Q R D K ≤ B) (v w : V) (m : ℕ)
    (h : P (S.x w) ∈ box (P (S.x v)) m) : G.Link v w (B*(m+1)) := by
  let C := S.chart hp hd hB
  apply C.charts.link_of_box v v w
  change P (S.x w) - P (S.x v) ∈ box (P (S.x v) - P (S.x v)) m
  simpa only [mem_box,Pi.sub_apply,sub_sub_sub_cancel_right] using h

/-- Enumerate a bounded neighbourhood using only stars and edge endpoints. -/
def ball (v : V) : ℕ → Finset V
  | 0 => {v}
  | k+1 => insert v ((S.star v).biUnion fun e =>
    (if G.src e = v then ball (G.dst e) k else ∅) ∪
    (if G.dst e = v then ball (G.src e) k else ∅))

theorem mem_ball (v w : V) (k : ℕ) : w ∈ S.ball v k ↔ G.Link v w k := by
  induction k generalizing v with
  | zero => rw [ball,Finset.mem_singleton,Graph.Link,eq_comm]
  | succ k ih =>
    rw [ball,Finset.mem_insert,Finset.mem_biUnion,Graph.Link]
    have aux (a : V) (p : Prop) [Decidable p] :
        w ∈ (if p then S.ball a k else ∅) ↔ p ∧ G.Link a w k := by
      by_cases h : p <;> simp [h,ih]
    simp only [Finset.mem_union,aux,S.mem_star]
    constructor
    · rintro (he|⟨e,_,h⟩)
      · exact .inl he.symm
      · exact .inr ⟨e,h⟩
    · rintro (he|⟨e,h⟩)
      · exact .inl he.symm
      · exact .inr ⟨e,h.imp And.left And.left,h⟩

/-- Enumerating at most B*(m+1) edges, then testing the projected difference,
recovers the whole box preimage without referring to fibre representatives. -/
theorem box_filter (hp : Function.Surjective P) (hd : Discrete P)
    (hB : bound P hd Q R D K ≤ B) (v : V) (m : ℕ) :
    (S.chart hp hd hB).charts.atlas.verts v m =
      (S.ball v (B*(m+1))).filter fun w => P (S.x w - S.x v) ∈ box 0 m := by
  ext w
  rw [Atlas.mem_verts,Finset.mem_filter,S.mem_ball]
  change P (S.x w) - P (S.x v) ∈ box 0 m ↔ _
  rw [map_sub]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  apply S.box_link hp hd hB
  simpa only [mem_box,Pi.sub_apply,Pi.zero_apply,sub_zero] using h

end Component

/-- The same B works for all graphs, with no restriction on the size of V or E. -/
theorem uniform (P : Γ →+ Grid d) (hp : Function.Surjective P) (hd : Discrete P)
    (Q : ℕ) (R : ℝ) (D : Finset Γ) (K : Γ → ℕ) :
    ∃ B ≥ Q, ∀ {V E : Type} (G : Graph V E) (S : Component G P Q R D K),
      ∃ C : Chart G d B, C.π = P ∘ S.x ∧ C.star = S.star :=
  ⟨bound P hd Q R D K,le_bound P hd Q R D K,fun _ S =>
    ⟨S.chart hp hd le_rfl,rfl,rfl⟩⟩

end Rounding.Lattice
