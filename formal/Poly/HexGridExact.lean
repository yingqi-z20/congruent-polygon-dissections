module

public import Poly.HexGridShell

@[expose] public section

/-! From covering to exact multiplicity. Selecting one preimage per board
cell is an injection between finite sets of the same size. This also
rules out stray cells. -/

namespace Poly.HexGrid

theorem board_exact {s : ℕ} {ι : Type} [Fintype ι] (g : ι → Site)
    (hcard : Fintype.card ι = 6 * s^2)
    (hcover : ∀ p, board s p → ∃ i, g i = p) :
    ∃ e : ι ≃ {p : Site // board s p}, ∀ i, (e i).val = g i := by
  choose k hk using (fun c : Chart s => hcover _ (chart_board c))
  have hi : Function.Injective k := by
    intro c d he
    apply chart_inj s
    exact (hk c).symm.trans ((congrArg g he).trans (hk d))
  let a := Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr
    ⟨hi, (chart_size s).trans hcard.symm⟩)
  refine ⟨a.symm.trans (chartEquiv s), ?_⟩
  intro i
  change chart s (a.symm i) = g i
  rw [← hk]
  exact congrArg g (a.apply_symm_apply i)

/-- The shell theorem, including all three rotations, no extraneous
cells and uniqueness for every lattice triangle, also when `n = 0`. -/
theorem shell_exact (n : ℕ) :
    ∃ e : Shell n × Fin 6 ≃ {p : Site // board (n+3) p ∧ ¬ board n p},
      ∀ i j, (e (i,j)).val = act (shell n i) (prot j) := by
  let f := fun a : Shell n × Fin 6 => act (shell n a.1) (prot a.2)
  let g := Sum.elim (chart n) f
  have hcard : Fintype.card (Chart n ⊕ Shell n × Fin 6) = 6 * (n+3)^2 := by
    rw [Fintype.card_sum, chart_size, Fintype.card_prod, shell_size, Fintype.card_fin]
    ring
  have hcov (p : Site) (hp : board (n+3) p) : ∃ i, g i = p := by
    by_cases hn : board n p
    · obtain ⟨c,hc⟩ := chart_surj hn
      exact ⟨.inl c,hc⟩
    · obtain ⟨i,j,h⟩ := shell_covers hp hn
      exact ⟨.inr (i,j),h⟩
  obtain ⟨e,he⟩ := board_exact g hcard hcov
  have inj : Function.Injective g := by
    intro a b hab
    exact e.injective (Subtype.ext ((he a).trans (hab.trans (he b).symm)))
  have mem (a : Shell n × Fin 6) : board (n+3) (f a) ∧ ¬ board n (f a) := by
    constructor
    · change board (n+3) (g (.inr a))
      rw [← he]
      exact (e (.inr a)).property
    · intro h
      obtain ⟨c,hc⟩ := chart_surj h
      exact Sum.inl_ne_inr (inj (show g (.inl c) = g (.inr a) from hc))
  let f' : Shell n × Fin 6 → {p : Site // board (n+3) p ∧ ¬ board n p} :=
    fun a => ⟨f a,mem a⟩
  have hf : Function.Bijective f' := by
    constructor
    · intro a b h
      exact Sum.inr.inj (inj (show g (.inr a) = g (.inr b) from congrArg Subtype.val h))
    · rintro ⟨p,hp,hn⟩
      obtain ⟨i,j,h⟩ := shell_covers hp hn
      exact ⟨(i,j), Subtype.ext h⟩
  exact ⟨Equiv.ofBijective f' hf, fun _ _ => rfl⟩

/-- `s²` rigid placements covering the board. -/
def Cover (s : ℕ) (tile : Fin 6 → Site) (f : Fin (s^2) → Pose) : Prop :=
  ∀ p, board s p → ∃ i j, act (f i) (tile j) = p

theorem cover_of_chart {s : ℕ} {tile : Fin 6 → Site} {f : Fin (s^2) → Pose}
    (h : ∀ (r : Fin 3) (b : Bool) (i j : Fin s),
      ∃ m q, act (f m) (tile q) = chart s (r,b,i,j)) :
    Cover s tile f := by
  intro p hp
  obtain ⟨⟨r,b,i,j⟩,rfl⟩ := chart_surj hp
  exact h r b i j

theorem Cover.exact {s : ℕ} {tile : Fin 6 → Site} {f : Fin (s^2) → Pose}
    (h : Cover s tile f) :
    ∃ e : Fin (s^2) × Fin 6 ≃ {p : Site // board s p},
      ∀ i j, (e (i,j)).val = act (f i) (tile j) := by
  let g := fun a : Fin (s^2) × Fin 6 => act (f a.1) (tile a.2)
  have hcard : Fintype.card (Fin (s^2) × Fin 6) = 6 * s^2 := by simp [mul_comm]
  have hcov (p : Site) (hp : board s p) : ∃ i, g i = p := by
    obtain ⟨i,j,hij⟩ := h p hp
    exact ⟨(i,j),hij⟩
  obtain ⟨e,he⟩ := board_exact g hcard hcov
  exact ⟨e,fun i j => he (i,j)⟩

theorem add_shell {n : ℕ} {f : Fin (n^2) → Pose} (h : Cover n prot f) :
    ∃ f, Cover (n+3) prot f := by
  have hc : Fintype.card (Fin (n^2) ⊕ Shell n) = (n+3)^2 := by
    rw [Fintype.card_sum, Fintype.card_fin, shell_size]
    ring
  let d := Fintype.equivFinOfCardEq hc
  refine ⟨(Sum.elim f (shell n)) ∘ d.symm, ?_⟩
  intro p hp
  by_cases hn : board n p
  · obtain ⟨i,j,hij⟩ := h p hn
    exact ⟨d (.inl i), j, by simp [hij]⟩
  · obtain ⟨i,j,hij⟩ := shell_covers hp hn
    exact ⟨d (.inr i), j, by simp [hij]⟩

end Poly.HexGrid
