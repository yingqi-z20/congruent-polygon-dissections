module

public import Rounding.GenerateRoutes

@[expose] public section

/-! A planar fundamental domain and generating paths supply the component data. -/

noncomputable section
namespace Rounding.Generate
open scoped Classical

variable {Γ : AddSubgroup ℂ} {d Q B n m : ℕ} {P : Γ →+ Grid d}
    {R : ℝ} {D : Finset Γ} {V E : Type} {G : Graph V E}
    {Δ : Set Γ}

structure Positions (G : Graph V E) (Γ : AddSubgroup ℂ) (Q : ℕ) (R : ℝ) (D : Finset Γ) where
  x : V → Γ
  width : ∀ v w, ‖((x w - x v : Γ) : ℂ)‖ ≤ R
  step : ∀ e, x (G.dst e) - x (G.src e) ∈ D
  same : Γ → Finset V
  mem_same : ∀ a v, v ∈ same a ↔ x v = a
  count : ∀ a, (same a).card ≤ Q
  star : V → Finset E
  mem_star : ∀ v e, e ∈ star v ↔ G.src e = v ∨ G.dst e = v
  degree : ∀ v, (star v).card ≤ Q

def Positions.component (X : Positions G Γ Q R D) (P : Γ →+ Grid d)
    (hΔ : AddSubgroup.closure Δ = ⊤) (s : Γ → V) (hcover : ∀ a, P (a - X.x (s a)) = 0)
    (hf : ∀ v, G.Link v (s (X.x v)) n) (hs : Steps G s Δ m) :
    Lattice.Component G P Q R D (K Δ hΔ n m) where
  x := X.x
  width := X.width
  cover a := ⟨s a,hcover a⟩
  step := X.step
  route := route hΔ X.x s hf hs
  same := X.same
  mem_same := X.mem_same
  count := X.count
  star := X.star
  mem_star := X.mem_star
  degree := X.degree

/-- The difference of two coordinates in a disk of radius R is at most 2R,
independently of the base point of the coset. -/
theorem width_of_norm (base : ℂ) (x : V → Γ) (h : ∀ v, ‖base + (x v:ℂ)‖ ≤ R)
    (v w : V) : ‖((x w - x v : Γ):ℂ)‖ ≤ 2*R := by
  rw [AddSubgroup.coe_sub,← add_sub_add_left_eq_sub (x w:ℂ) (x v:ℂ) base,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h w) (h v))

/-- A physical representative reduced by an element of L is always
congruent to its input in the projected grid. -/
theorem projected {L : AddSubgroup ℂ} (hle : L ≤ P.ker.map Γ.subtype)
    {base : ℂ} {a b : Γ} (h : base + (b:ℂ) - (base + (a:ℂ)) ∈ L) : P (a - b) = 0 := by
  obtain ⟨u,hu,he⟩ := AddSubgroup.mem_map.mp (hle h)
  have hu' : u = b - a := by
    apply Subtype.ext
    simpa only [AddSubgroup.subtype_apply,AddSubgroup.coe_sub,add_sub_add_left_eq_sub] using he
  change P u = 0 at hu
  rw [hu',map_sub,sub_eq_zero] at hu
  rw [map_sub,hu,sub_self]

/-- Construct representatives for a prescribed physical reduction. -/
theorem representatives_of_reduction {L : AddSubgroup ℂ} (hle : L ≤ P.ker.map Γ.subtype)
    (F : Set ℂ) (red : ℂ → ℂ) (hL : ∀ z, red z - z ∈ L) (hF : ∀ z, red z ∈ F)
    (base : ℂ) (x : V → Γ) (hr : ∀ a : Γ, base + (a:ℂ) ∈ F → ∃ v, x v = a) :
    ∃ s : Γ → V, ∀ a, P (a - x (s a)) = 0 ∧ base + (x (s a):ℂ) = red (base + (a:ℂ)) := by
  have aux (a : Γ) : ∃ v, P (a - x v) = 0 ∧ base + (x v:ℂ) = red (base + (a:ℂ)) := by
    obtain ⟨b,_,hb⟩ := AddSubgroup.mem_map.mp (hle (hL (base + (a:ℂ))))
    change (b:ℂ) = red (base + (a:ℂ)) - (base + (a:ℂ)) at hb
    have he : base + ((a+b : Γ):ℂ) = red (base + (a:ℂ)) := by
      rw [AddSubgroup.coe_add,hb,← add_assoc,add_sub_cancel]
    obtain ⟨v,hv⟩ := hr (a+b) (by rw [he]; exact hF _)
    rw [← hv] at he
    exact ⟨v,projected (base := base) hle (by rw [he]; exact hL _),he⟩
  choose s hs using aux
  exact ⟨s,hs⟩

theorem representatives {L : AddSubgroup ℂ} (hle : L ≤ P.ker.map Γ.subtype)
    (F : Set ℂ) (hc : ∀ z : ℂ, ∃ l : L, (l:ℂ) + z ∈ F)
    (base : ℂ) (x : V → Γ) (hr : ∀ a : Γ, base + (a:ℂ) ∈ F → ∃ v, x v = a) :
    ∃ s : Γ → V, ∀ a, P (a - x (s a)) = 0 ∧ base + (x (s a):ℂ) ∈ F := by
  choose l hl using hc
  obtain ⟨s,hs⟩ := representatives_of_reduction hle F (fun z => (l z:ℂ)+z)
    (fun z => by simp only [add_sub_cancel_right]; exact (l z).property) hl base x hr
  exact ⟨s,fun a => ⟨(hs a).1,by rw [(hs a).2]; exact hl _⟩⟩

/-- If the fundamental domain is realized on a specified layer U, all
representatives may be chosen on that same layer. -/
theorem representatives_on {L : AddSubgroup ℂ} (hle : L ≤ P.ker.map Γ.subtype)
    (F : Set ℂ) (hc : ∀ z : ℂ, ∃ l : L, (l:ℂ) + z ∈ F)
    (base : ℂ) (x : V → Γ) (U : Set V)
    (hr : ∀ a : Γ, base + (a:ℂ) ∈ F → ∃ v ∈ U, x v = a) :
    ∃ s : Γ → V, ∀ a, s a ∈ U ∧ P (a - x (s a)) = 0 ∧ base + (x (s a):ℂ) ∈ F := by
  have h (a : Γ) (ha : base + (a:ℂ) ∈ F) : ∃ v : U, x v.val = a := by
    obtain ⟨v,hv,he⟩ := hr a ha
    exact ⟨⟨v,hv⟩,he⟩
  obtain ⟨s,hs⟩ := representatives hle F hc base (fun v : U => x v.val) h
  exact ⟨fun a => (s a).val,fun a => ⟨(s a).property,hs a⟩⟩

/-- Make the component directly from representatives modulo L, including
situations where L is a proper subgroup of the projection kernel. -/
def Positions.fromDomain (X : Positions G Γ Q R D) {L : AddSubgroup ℂ}
    (hle : L ≤ P.ker.map Γ.subtype) (hΔ : AddSubgroup.closure Δ = ⊤)
    (base : ℂ) (s : Γ → V)
    (hrep : ∀ a, base + (X.x (s a):ℂ) - (base + (a:ℂ)) ∈ L)
    (hf : ∀ v, G.Link v (s (X.x v)) n) (hs : Steps G s Δ m) :
    Lattice.Component G P Q R D (K Δ hΔ n m) :=
  X.component P hΔ s (fun a => projected hle (hrep a)) hf hs

end Rounding.Generate
