module

public import TrianglePieces.Lens

@[expose] public section

/-! At surplus one the nonconcentric case allows at most two triangles
per prototype. With two triangles, the four vertices force obtuse
contributions on both minor arcs of a lens. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta
open scoped Classical Real

variable {n k t : ℕ} {a b c d x y z p q u w : ℂ}

theorem Tri.of_three (T : Tri) (ha : a ∈ T.pts) (hb : b ∈ T.pts) (hc : c ∈ T.pts)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : T.pts = {a,b,c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,ha,hb,hc]
  simp [T.card,hab,hac,hbc]

theorem Tri.mass_at (T : Tri) (ha : a ∈ T.pts) (hb : b ∈ T.pts) (hc : c ∈ T.pts)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : T.mass a = ang a b c := by
  have h₁ := ang_swap T.a T.b T.c
  have h₂ := ang_swap T.b T.c T.a
  have h₃ := ang_swap T.c T.a T.b
  obtain ⟨_,_,_⟩ := T.ne
  simp only [Tri.pts,Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  unfold Tri.mass
  grind

namespace Diagram
variable (A : Diagram n k t) {i j : Fin k}

theorem base_at (hu : u ∈ A.V) : ∃ l, u ∈ (A.T l).pts := by
  simpa [V] using hu

theorem not_shared (hn : 3 ≤ n) (he : k*t = n-1) (i : Fin k) :
    ∃ u, ∀ z ∈ A.V, A.D.f i z ∉ verts n → z = u := by
  by_cases h : ∃ u ∈ A.V, A.D.f i u ∉ verts n
  · obtain ⟨u,hu,hu'⟩ := h
    exact ⟨u,fun z hz hz' => (A.D.f i).injective (A.one_extra hn he hz hu hz' hu')⟩
  exact ⟨0,fun z hz hz' => (h ⟨z,hz,hz'⟩).elim⟩

theorem two_cost (hn : 3 ≤ n) (he : k*t = n-1) (hi : i ≠ j)
    (hu : u ∈ A.V) (hw : w ∈ A.V) (hui : A.D.f i u ∉ verts n)
    (hwj : A.D.f j w ∉ verts n) : A.base u + A.base w ≤ π := by
  have h := A.pair_le hi (A.D.f i u)
  rw [A.cost_move,A.one_extra hn he hu hw hui hwj,A.cost_move] at h
  exact h.trans (A.extra_cap hn he (A.inU j hw) hwj)

end Diagram

private theorem in_three (T : Tri) (h : T.pts ⊆ ({a,b,c,d} : Finset ℂ)) (ha : a ∉ T.pts) :
    b ∈ T.pts ∧ c ∈ T.pts ∧ d ∈ T.pts := by
  have hs : T.pts ⊆ ({b,c,d} : Finset ℂ) := by
    intro u hu
    rcases Finset.mem_insert.mp (h hu) with rfl|h'
    · contradiction
    exact h'
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [T.card]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
  simp [he]

namespace Diagram

variable (A : Diagram n k 2) {i j : Fin k}

theorem four : 4 ≤ A.V.card := by
  have h (j : Fin 2) := Finset.card_le_card (A.subV j)
  by_contra! hn
  have he (j : Fin 2) := Finset.eq_of_subset_of_card_le (A.subV j)
    (by rw [Tri.card]; omega)
  have hf : (A.T 0).body = (A.T 1).body := by rw [← Tri.hull,← Tri.hull,he,he]
  obtain ⟨z,hz⟩ := (A.T 0).thick
  change z ∈ interior (A.T 0).body at hz
  exact disjoint_left.mp (A.tile.apart (show (0:Fin 2) ≠ 1 by decide)) hz (hf ▸ hz)

private theorem lens_angle (hv : A.V = {u,w,p,q})
    (hu : Arc c d p q u) (hw : Arc d c p q w) :
    π/2 < A.base u := by
  have hwu : w ≠ u := fun e => hw.uc.ne (e.symm ▸ hu.ud)
  have hu' : u ∈ A.V := by simp [hv]
  have hp : p ∈ A.V := by simp [hv]
  have hq : q ∈ A.V := by simp [hv]
  by_cases h : ∃ l, u ∈ (A.T l).pts ∧ p ∈ (A.T l).pts ∧ q ∈ (A.T l).pts
  · obtain ⟨l,hl,hlp,hlq⟩ := h
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun l => (A.T l).mass u)
      (fun _ _ => Tri.mass_nn _ _) (Finset.mem_univ l))
    rw [Tri.mass_at _ hl hlp hlq hu.pu.symm hu.qu.symm hu.pq]
    exact hu.wide
  have allu (l : Fin 2) : u ∈ (A.T l).pts := by
    by_contra h₀
    obtain ⟨h₁,h₂,h₃⟩ := in_three (A.T l) (hv ▸ A.subV l : (A.T l).pts ⊆ {u,w,p,q}) h₀
    obtain ⟨m,hmu⟩ := A.base_at hu'
    have hn : l ≠ m := by rintro rfl; contradiction
    by_cases hmp : p ∈ (A.T m).pts
    · have hmq : q ∉ (A.T m).pts := fun hmq => h ⟨m,hmu,hmp,hmq⟩
      have hm : (A.T m).pts ⊆ {q,u,w,p} := by
        rw [show ({q,u,w,p} : Finset ℂ) = A.V by rw [hv]; ext; simp; tauto]
        exact A.subV m
      obtain ⟨_,hmw,_⟩ := in_three _ hm hmq
      exact overlap (A.T l).cell.body (A.T m).cell.body ((A.T l).mem h₂) ((A.T l).mem h₁)
        ((A.T l).mem h₃) ((A.T m).mem hmp) ((A.T m).mem hmw) ((A.T m).mem hmu)
        (hw.same_side hu) (A.tile.apart hn)
    have hm : (A.T m).pts ⊆ {p,u,w,q} := by
      rw [show ({p,u,w,q} : Finset ℂ) = A.V by rw [hv]; ext; simp; tauto]
      exact A.subV m
    obtain ⟨_,hmw,hmq⟩ := in_three _ hm hmp
    exact overlap (A.T l).cell.body (A.T m).cell.body ((A.T l).mem h₃) ((A.T l).mem h₁)
      ((A.T l).mem h₂) ((A.T m).mem hmq) ((A.T m).mem hmw) ((A.T m).mem hmu)
      (hw.swap.same_side hu.swap) (A.tile.apart hn)
  obtain ⟨l,hl⟩ := A.base_at hp
  obtain ⟨m,hm⟩ := A.base_at hq
  have hlq : q ∉ (A.T l).pts := fun hh => h ⟨l,allu l,hl,hh⟩
  have hmp : p ∉ (A.T m).pts := fun hh => h ⟨m,allu m,hh,hm⟩
  have hlw : w ∈ (A.T l).pts := by
    have hs : (A.T l).pts ⊆ {q,u,w,p} := by
      rw [show ({q,u,w,p} : Finset ℂ) = A.V by rw [hv]; ext; simp; tauto]
      exact A.subV l
    exact (in_three _ hs hlq).2.1
  have hmw : w ∈ (A.T m).pts := by
    have hs : (A.T m).pts ⊆ {p,u,w,q} := by
      rw [show ({p,u,w,q} : Finset ℂ) = A.V by rw [hv]; ext; simp; tauto]
      exact A.subV m
    exact (in_three _ hs hmp).2.1
  have hlm : l ≠ m := by rintro rfl; contradiction
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => (A.T l).mass u)
    (Finset.subset_univ ({l,m} : Finset (Fin 2))) (fun _ _ _ => Tri.mass_nn _ _)
  rw [Finset.sum_pair hlm,Tri.mass_at _ (allu l) hl hlw hu.pu.symm hwu.symm hw.pu,
    Tri.mass_at _ (allu m) hmw hm hwu.symm hu.qu.symm hw.qu.symm] at hle
  exact (hu.wide.trans_le (ang_triangle hu.pu hwu hu.qu)).trans_le hle

include A in
theorem no_two (hn : 3 ≤ n) (hd : ¬ k ∣ 2*n) (he : k*2 = n-1) : False := by
  obtain ⟨i,j,hij⟩ := A.distinct hn hd
  obtain ⟨u,hu⟩ := A.not_shared hn he i
  obtain ⟨w,hw⟩ := A.not_shared hn he j
  have hs : A.V ⊆ insert u (insert w (A.shared i j)) := by
    intro z hz
    by_cases hi : A.D.f i z ∈ verts n
    · by_cases hj : A.D.f j z ∈ verts n
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hz,hi,hj⟩))
      · rw [hw z hz hj]; simp
    rw [hu z hz hi]; simp
  have hn' : 0 < n := by omega
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_insert_le u (insert w (A.shared i j))
  have h₃ := Finset.card_insert_le w (A.shared i j)
  have h₄ := A.shared_card hn' hij
  have h₅ := A.four
  have hv := Finset.eq_of_subset_of_card_le hs (by omega)
  have hnuw : u ≠ w := by rintro rfl; rw [Finset.insert_idem] at h₁; omega
  have hnu : u ∉ A.shared i j := by
    intro hm
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hm)] at h₁
    omega
  have hnw : w ∉ A.shared i j := by
    intro hm
    rw [Finset.insert_eq_of_mem hm] at h₁
    have := Finset.card_insert_le u (A.shared i j)
    omega
  have uv : u ∈ A.V := by rw [hv]; simp
  have wv : w ∈ A.V := by rw [hv]; simp
  have uj : A.D.f j u ∈ verts n := by_contra fun h => hnuw (hw _ uv h)
  have wi : A.D.f i w ∈ verts n := by_contra fun h => hnuw (hu _ wv h).symm
  have ui : A.D.f i u ∉ verts n := fun h => hnu (Finset.mem_filter.mpr ⟨uv,h,uj⟩)
  have wj : A.D.f j w ∉ verts n := fun h => hnw (Finset.mem_filter.mpr ⟨wv,wi,h⟩)
  obtain ⟨p,q,hpq,hs'⟩ := Finset.card_eq_two.mp (show (A.shared i j).card = 2 by omega)
  obtain ⟨_,hp,hp'⟩ := Finset.mem_filter.mp (show p ∈ A.shared i j by rw [hs']; simp)
  obtain ⟨_,hq,hq'⟩ := Finset.mem_filter.mp (show q ∈ A.shared i j by rw [hs']; simp)
  have au : Arc (A.center i) (A.center j) p q u :=
    ⟨hij,hpq,A.on_circle hn' hp,A.on_circle hn' hp',A.on_circle hn' hq,A.on_circle hn' hq',
     A.inside hn' uv ui,A.on_circle hn' uj⟩
  have aw : Arc (A.center j) (A.center i) p q w :=
    ⟨hij.symm,hpq,au.pd,au.pc,au.qd,au.qc,A.inside hn' wv wj,A.on_circle hn' wi⟩
  rw [hs'] at hv
  have hv' : A.V = {w,u,p,q} := by rw [hv,Finset.insert_comm]
  have hcap := A.two_cost hn he (fun he => hij (congrArg A.center he)) uv wv ui wj
  linarith [A.lens_angle hv au aw,A.lens_angle hv' aw au]

end Diagram
end Poly.Pieces
