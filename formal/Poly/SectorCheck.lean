module

public import Poly.SectorCheckA

@[expose] public section

/-! Finite verification of the translation-sector restrictions.
The proof only uses a neighborhood of a size increase in the periodic
field. There is no bound on the period. -/
namespace Poly.Lift.Restrict

private theorem rise_exists {D : Field} {r α : ℝ} (hp : Parameter D r α)
    (hc : Check.Periodic D) : ∃ i, (D i).length < (D (i+1)).length := by
  by_contra! hn
  apply uniform_impossible hp hc
  obtain ⟨n,hn',he⟩ := hc
  have ha : Antitone (fun j => (D j).length) := antitone_nat_of_succ_le hn
  intro i
  have hh : (D (i+n)).length ≤ (D (i+1)).length := ha (by omega)
  rw [he] at hh
  exact hh.antisymm (hn i)

theorem check {K : Kind} {D : Field} {r α : ℝ}
    (hp : Parameter D r α) (he : Extra K r) (hs : ∀ j, D j ∈ states K) (hf : Fits K D)
    (hc : ∃ n : ℕ, 0 < n ∧ ∀ j, D (j+n) = D j) : Survives K D := by
  obtain rfl := Check.must_A hp hs hf hc
  obtain ⟨i,hi⟩ := rise_exists hp hc
  obtain ⟨L,hm,hl⟩ := Check.find_form hp he hs
  have hn : Check.transition D i ∈ Check.rises (Check.edges .A L) :=
    List.mem_filter.mpr ⟨Check.edge_mem hc hs hl i,decide_eq_true hi⟩
  have hv : L ∈ Check.liveForms := by
    rw [Check.liveForms,List.mem_filter,Bool.not_eq_true',List.isEmpty_eq_false_iff]
    exact ⟨hm,List.ne_nil_of_mem hn⟩
  exact Check.inspect_ok hf hc hs hl (Check.verified L hv) i hi

end Poly.Lift.Restrict
