module

public import Poly.SectorFive
public import Poly.SectorRatioA
public import Poly.SectorFits
public import Poly.SectorResidue
public import Poly.SectorParameter
public import Poly.SectorCheck

@[expose] public section

/-! Necessity in the real-shift sector model. We use the integer
endpoint equations and a finite local test. In particular there is no
bound on the number of sides or the number of polygonal components. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical
variable {d k j : ℕ} {T : Template} {A : Fin k → Move} {u v : Fin k}
    {K : Kind} {S : Table} {D : Field} {w L : ℝ} {U : State} {G : Reading}

theorem count_decode (hs : Scale K S.w L) (hU : U ∈ states K)
    (he : S.state d j = decode K S.w L U) (b : Bool) :
    count U b = S.num d j b := by
  let p (a : RealActor) := a.2.2 == b
  have ho : ((U.map (inflate K S.w L)).filter p).toFinset =
      (S.state d j).filter fun a => a.2.2 = b := by
    rw [List.toFinset_filter,he]
    ext x
    simp [decode,p]
  rw [Table.num,← ho,List.toFinset_card_of_nodup ((hs.nodup hU).filter p),
    List.filter_map,List.length_map]
  rfl

theorem sum_moveA (hs : Scale .A w L) (hU : U ∈ states .A) (f : RealActor → ℕ) :
    (∑ a ∈ decode .A w L U, f a) =
      (U.map fun a => f (a.1,if a.2.1 = 0 then 0 else w,a.2.2)).sum := by
  rw [decode,List.sum_toFinset _ (hs.nodup hU),List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hi := shift_index hU ha
  have he : coord .A w L a.2.1 = if a.2.1 = 0 then 0 else w := by
    rcases hi with e|e|e|⟨e,_⟩
    · simp [e]
    · rw [e,hs.top]; rfl
    · rw [e]; exact coord_zero ..
    · contradiction
  simp only [Function.comp_apply,inflate,he]

theorem reject (hw : 0 < S.w) (hh : 2*S.w ≤ 1) (hs : Scale K S.w L)
    (hD : ∀ j, D j ∈ states K) (he : ∀ j, S.state d j = decode K S.w L (D j))
    (hr : Readings S d false G) (hc : Survives K D) : False := by
  obtain ⟨rfl,a,b,i,j,k,hi,hi',hj,hj',hk,hk'⟩ := hc
  apply residue hr hw hh a b
  intro f p h
  have row (n : ℕ) : rowA G S.w f p (D n) (D (n+1)) = 1 := by
    have heq := hr.exact n f p h
    rwa [edge,he,he,sum_moveA hs (hD n),sum_moveA hs (hD (n+1))] at heq
  exact ⟨by simpa only [hi,hi'] using row i,by simpa only [hj,hj'] using row j,
    by simpa only [hk,hk'] using row k⟩

theorem extremes (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (h₀ : 2*d < k) (h₁ : k < 2*(2*d)) : ∃ i j, Extremes A i j := by
  have hn : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => (A i).shift) hn
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => (A i).shift) hn
  refine ⟨i,j,fun x => hi x (Finset.mem_univ _),fun x => hj x (Finset.mem_univ _),?_⟩
  by_contra! h
  have he : ∀ x, (A x).shift = (A i).shift := fun x =>
    ((hj x (Finset.mem_univ _)).trans h).antisymm (hi x (Finset.mem_univ _))
  have hdiv := equal_shift_dvd hd hl ht i he
  rw [Fintype.card_fin] at hdiv
  obtain ⟨m,hm⟩ := hdiv
  rcases le_or_gt 2 m with h₂|h₂
  · have := Nat.mul_le_mul_left k h₂
    omega
  · interval_cases m <;> simp at hm <;> omega

theorem necessary (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (h₀ : 2*d < k) (h₁ : k < 2*(2*d)) :
    2*k = 3*(2*d) ∨ 3*k = 5*(2*d) := by
  by_contra! hbad
  obtain ⟨h₂,h₃⟩ := hbad
  obtain ⟨i,j,hij⟩ := extremes hd hl ht h₀ h₁
  let lo := (A i).shift
  let hi := (A j).shift
  obtain ⟨o,ho⟩ := parameter (lo := lo) (hi := hi) hd hl ht h₀ h₁ h₂ h₃
  obtain ⟨s,K,L,h⟩ := five_cases hd hl ht hij h₀ h₁ h₂ o
  let S := table d A lo hi s o
  have hp : ∀ t, S.ray (t+2*d) = S.ray t := table_period d A lo hi s o
  have hw : 0 < S.w := sub_pos.mpr hij.lt
  have hh : 2*S.w ≤ 1 := by
    change 2*((A j).shift-(A i).shift) ≤ 1
    linarith [shift_span_le_half hd hl ht i j]
  obtain ⟨D,hD,he,hper⟩ := h.periodic hp
  obtain ⟨α,hα⟩ := ho s D (fun t => count_decode h.1 (hD t) (he t))
  have hc : ∀ c : Bool, ∃ G, Readings S d c G := readings hd hl ht i j s o
  have hf := fits h.1 hh hp hc hD he (fun t => h.1.nodup (hD t))
  have hx : Extra K (k / (2*(d:ℝ))) := by
    intro hk
    subst K
    exact extraA hd hl ht i j h₀ h rfl
  have hu := check hα hx hD hf ⟨2*d,by omega,hper⟩
  obtain ⟨G,hr⟩ := hc false
  exact reject hw hh h.1 hD he hr hu

end Poly.Lift.Restrict

namespace Poly.Lift

/-- In the open interval from one to two pieces per side only the
two known ratios occur in the real-shift sector model. -/
theorem Model.ratios {n k : ℕ} (hm : Model n k) (h₀ : n < k) (h₁ : k < 2*n) :
    2*k = 3*n ∨ 3*k = 5*n := by
  obtain ⟨d,hd,rfl,T,A,hl,ht⟩ := hm
  exact Restrict.necessary hd hl ht h₀ h₁

theorem no_decagon_sixteen : ¬ Model 10 16 := by
  intro hm
  have := hm.ratios (by decide) (by decide)
  omega

end Poly.Lift
