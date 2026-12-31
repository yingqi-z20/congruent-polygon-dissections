module

public import Rounding.Orbit
public import Rounding.Cyclotomic

@[expose] public section

/-! Rotation of the actual step group and the exceptional-point test
for the component isomorphism in lemma D of `families/整格坐标.md`. -/

noncomputable section
namespace Rounding.Orbit
variable {V E H : Type} {G : Graph V E} {n : ℕ} {ζ : ℂ}

theorem cyclotomic_rotate (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (s : ℂ) (k : ℕ) :
    (cyclotomicGroup s ζ).map (AddMonoidHom.mulLeft (ζ^k)) = cyclotomicGroup s ζ := by
  apply le_antisymm
  · apply AddSubgroup.map_le_iff_le_comap.mpr
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    change ζ^k * (s * ζ^j) ∈ cyclotomicGroup s ζ
    apply AddSubgroup.subset_closure
    exact ⟨k+j,by dsimp; rw [pow_add,mul_left_comm s]⟩
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    have hle : k ≤ j + k*n := (Nat.le_mul_of_pos_right k hn).trans (Nat.le_add_left _ _)
    refine AddSubgroup.mem_map.mpr ⟨s * ζ^(j + k*n - k),
      AddSubgroup.subset_closure ⟨_,rfl⟩,?_⟩
    change ζ^k * (s * ζ^(j + k*n - k)) = s * ζ^j
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hle,pow_add,mul_comm k n,pow_mul,hζ.pow_eq_one,
      one_pow,mul_one]

variable [Group H] [MulAction H V] [MulAction H E]

namespace Action
/-- A fixed root suffices. Every edge is a step and every nonidentity
rotation moves that root outside its additive coset. -/
def cyclotomicIso (A : Action G H) (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (s : ℂ) (pos : V → ℂ) (k : H → ℕ)
    (hstep : ∀ e, ∃ j : ℕ, pos (G.dst e) - pos (G.src e) = s * ζ^j)
    (hact : ∀ γ v, pos (γ • v) = ζ^(k γ) * pos v) (x : V)
    (hne : ∀ (γ : H), γ ≠ 1 → (1 - ζ^(k γ)) * pos x ∉ cyclotomicGroup s ζ) :
    Iso (component G x) (component A.graph (proj H x)) := by
  refine A.componentIsoAt (rotation_component (cyclotomicGroup s ζ) pos
    (fun γ => ζ^(k γ)) ?_ hact (fun γ => cyclotomic_rotate hn hζ s (k γ)) x hne)
  intro e
  obtain ⟨j,hj⟩ := hstep e
  exact AddSubgroup.subset_closure ⟨j,hj.symm⟩

end Action
end Rounding.Orbit
