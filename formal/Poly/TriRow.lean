module

public import Poly.TriRowRules

@[expose] public section

/-!
# From a word derivation to a tiled trapezoid

This is the geometric interpretation of §§3 and 4.1 of
`triangle_more/result/证明.md`. Each rule acts on genuine intervals of
integer points. All additional horizontal space is filled with straight bars.
-/

namespace Poly.TriWords
open Row TriBoard Set

variable {m H : ℕ} {u v : Word}

theorem Flow.realizes (hf : Flow m u v) : Realizes m u v := by
  induction hf with
  | refl _ => exact Realizes.congr rfl
  | trans _ _ ih jh => exact ih.trans jh
  | append _ _ ih jh => exact ih.append jh
  | congr e => exact Realizes.congr e
  | flip _ ih => exact ih.flip
  | vert j => exact Realizes.vert _ j
  | slant j => exact Realizes.slant _ j
  | flat j => exact Realizes.flat _ j
  | back j => exact Realizes.back _ j
  | diag j => exact Realizes.diag _ j
  | other j => exact Realizes.other _ j

/-- No lower bound or divisibility assumption on the height is needed for
this step. Divisibility becomes relevant when the trapezoid is widened. -/
theorem Flow.band_of_flow (hf : Flow m (run 0 H) (desc 0 H)) :
    ∃ b, Tiled m (TriBoard.band H b) := by
  obtain ⟨k,hk⟩ := hf.realizes.move
  rw [show (run 0 H).length = H from List.length_replicate] at hk
  have ht := (hk.extend H).tiled
  have h := amount_large m (k+H)
  let b := (amount m (k+H) - H).toNat
  have e : cells H (entry (run 0 H)) (bump (amount m (k+H)) (entry (desc 0 H))) =
      TriBoard.band H b := by
    ext p
    simp only [cells,bump,TriBoard.band,mem_ofPred_eq]
    by_cases hi : p.2.toNat < H
    · rw [entry_run _ hi,entry_desc _ hi]
      unfold b
      omega
    · omega
  exact ⟨b,e ▸ ht⟩

theorem Flow.band (_hm : 1 ≤ m) (_hH : 0 < H) (_hd : 2*m+1 ∣ H)
    (hf : Flow m (run 0 H) (desc 0 H)) : ∃ b, Tiled m (TriBoard.band H b) :=
  hf.band_of_flow

end Poly.TriWords
