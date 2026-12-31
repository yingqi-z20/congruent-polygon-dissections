module

public import Rounding.Pairing

@[expose] public section
/-! A single choice for each local pattern suffices to route all pairs.
The support and the label alphabet are finite. No path tie-breaking
depends on an absolute coordinate outside the finite affine tests. -/
noncomputable section
namespace Rounding.Pattern
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {P : Pattern Γ I S T} {D U : Set ℂ} {s : S} {t : T} {b : Γ} {r : Finset Γ}

theorem current_tests
    (hd : ∀ z ∈ D, ∀ a : Γ, z + (a:ℂ) ∈ D)
    (hl : ∀ i, Piecewise D (fun x => x ∈ P.legal i))
    (hp : Piecewise D (fun x => x ∈ U))
    (hex : ∀ z ∈ D, z ∈ U → ∃ u, P.LocalCurrent r z s t b u) :
    ∃ u : ℂ → I → Γ → ℤ, (∀ i a, Piecewise D (fun z => u z i a)) ∧
      (∀ z ∈ D, z ∈ U → P.LocalCurrent r z s t b (u z)) ∧
      ∀ z ∈ D, z ∉ U → u z = 0 := by
  let good (z : ℂ) := {u | P.LocalCurrent r z s t b u}
  let pick (A : Set (I → Γ → ℤ)) := if h : A.Nonempty then h.choose else 0
  let u (z : ℂ) := if z ∈ U then pick (good z) else 0
  have test (q : I × r) : Piecewise D (fun x => x + ((q.2.val : Γ):ℂ) ∈ P.legal q.1) := by
    let tr : ℂ →ᵃ[ℝ] ℂ :=
      { toFun := fun x => x + (q.2.val:ℂ)
        linear := LinearMap.id
        map_vadd' := fun y x => add_assoc x y _ }
    exact (hl _).comp_affine tr (fun x hx => hd x hx _)
  obtain ⟨u₀,hu⟩ := hp
  choose A ha using test
  refine ⟨u,?_,?_,fun _ _ h => ite_eq_right h⟩
  · intro i a
    refine ⟨u₀ ∪ Finset.univ.biUnion A,?_⟩
    intro x hx y hy h
    have hi (j : I) (c : Γ) (hc : c ∈ r) :
        x + (c:ℂ) ∈ P.legal j ↔ y + (c:ℂ) ∈ P.legal j := by
      apply Iff.of_eq
      exact ha (j,⟨c,hc⟩) x hx y hy fun l hl =>
        h l (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hl⟩))
    have he : good x = good y := by
      ext v
      change P.LocalCurrent r x s t b v ↔ P.LocalCurrent r y s t b v
      exact ⟨fun e => ⟨fun j c hn =>
        let hh := e.support j c hn
        ⟨hh.1,(hi j c hh.1).mp hh.2⟩,e.out,e.inp⟩,
        fun e => ⟨fun j c hn =>
          let hh := e.support j c hn
          ⟨hh.1,(hi j c hh.1).mpr hh.2⟩,e.out,e.inp⟩⟩
    have hm : (x ∈ U) = (y ∈ U) := hu x hx y hy (fun l hl => h l (Finset.mem_union_left _ hl))
    dsimp only [u]
    rw [hm,he]
  · intro z hz hm
    have hs : (good z).Nonempty := hex z hz hm
    unfold u pick
    rw [ite_eq_left hm,dite_eq_left hs]
    exact hs.choose_spec

end Rounding.Pattern
