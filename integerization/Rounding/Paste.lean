module

public import Rounding.PasteFinite

@[expose] public section

/-! Pasting over a possibly infinite family. A finite query requires only
the centres that contain one of its nonzero entries. All their packets are
viewed in the requested chart before being combined. -/

noncomputable section
namespace Rounding.Atlas
open scoped Classical

variable {V E : Type} {d B R R' : ℕ} {G : Graph V E} {A : Atlas G d B}
  {M N : ℝ} {z w : E → ℝ}

theorem Local.congr (h : A.Local R M z) (he : ∀ e, z e = w e) : A.Local R M w := by
  exact funext he ▸ h

theorem Local.mono (h : A.Local R M z) (hr : R ≤ R') (hm : M ≤ N) : A.Local R' N z := by
  intro c s
  obtain ⟨S, u, hs, hp, he⟩ := h c s
  obtain ⟨n, a, hb, hl, ht, ha⟩ := hp.mono hm
  refine ⟨S, u, hs, ⟨n, a, hb, ?_, ht, ha⟩, he⟩
  intro i e h₁ f h₂ h₃ h₄
  apply mem_box.mpr
  intro j
  exact (mem_box.mp (hl i e h₁ f h₂ h₃ h₄) j).trans (Int.ofNat_le.mpr hr)

private theorem nonneg {S : Finset E} {π : V → Grid d} (h : G.Packed S π R M z)
    {e : E} (he : e ∈ S) : 0 ≤ M := by
  obtain ⟨_, _, _, _, _, ha⟩ := h
  exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (ha e he)

theorem Local.add (h : A.Local R M z) (k : A.Local R N w) : A.Local R (M+N) (z+w) := by
  intro c s
  rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · refine ⟨∅, 0, Finset.Subset.refl _, ?_, by simp⟩
    exact ⟨0, fun _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp, by simp⟩
  obtain ⟨S, u, hs, hp, hu⟩ := h c s
  obtain ⟨T, v, ht, hq, hv⟩ := k c S
  have hp' := hp.extend_zero ht (nonneg hp (hs he))
  refine ⟨T, _, hs.trans ht, hp'.add hq, ?_⟩
  intro f hf
  simp only [Pi.add_apply, ite_eq_left (hs hf), hu f hf, hv f (hs hf)]

private theorem rechart (A : Atlas G d B) (c c' : V) {S : Finset E}
    (h : G.Packed S (A.π c) R M z) : G.Packed S (A.π c') (B * (B * (R+1))) M z := by
  obtain ⟨n, a, hb, hl, ht, ha⟩ := h
  refine ⟨n, a, hb, ?_, ht, ha⟩
  intro i e h₁ f h₂ h₃ h₄
  have hdist := A.geom.lower c _ _ _ (hl i e h₁ f h₂ h₃ h₄)
  have hup := A.geom.upper c' (G.src e) (G.src f)
  exact mem_box.mpr fun j =>
    (mem_box.mp hup j).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left B hdist))

theorem local_of_disjoint (A : Atlas G d B) (I : Set V) (S : V → Finset E) (z : E → ℝ)
    (hd : I.PairwiseDisjoint S)
    (hp : ∀ c ∈ I, G.Packed (S c) (A.π c) R M z)
    (hz : ∀ e, (∀ c ∈ I, e ∉ S c) → z e = 0)
    (hm : 0 ≤ M) : A.Local (B * (B * (R+1))) M z := by
  intro c s
  let t := s.filter fun e => z e ≠ 0
  have hex (e : t) : ∃ i ∈ I, e.val ∈ S i := by
    by_contra! h
    exact (Finset.mem_filter.mp e.2).2 (hz e h)
  choose centre hcentre hmem using hex
  let J := t.attach.image centre
  have hJ (i : J) : i.val ∈ I := by
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp i.2
    rw [← he]
    exact hcentre e
  let U (i : J) := S i.val
  let W := Finset.univ.biUnion U
  have hW : G.Packed W (A.π c) (B * (B * (R+1))) M z := by
    apply Graph.Packed.disjoint_union U
    · exact fun i j hij => hd (hJ i) (hJ j) (fun he => hij (Subtype.ext he))
    · exact fun i => rechart A i c (hp i (hJ i))
  refine ⟨s ∪ W, _, Finset.subset_union_left, hW.extend_zero Finset.subset_union_right hm, ?_⟩
  intro e he
  by_cases h : z e = 0
  · simp [h]
  · let f : t := ⟨e, Finset.mem_filter.mpr ⟨he, h⟩⟩
    let i : J := ⟨centre f, Finset.mem_image.mpr ⟨f, Finset.mem_attach _ _, rfl⟩⟩
    have heW : e ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem f⟩
    exact ite_eq_left heW

end Rounding.Atlas
