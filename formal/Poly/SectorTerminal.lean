module

public import Poly.SectorCode
public import Poly.SectorSignChange

@[expose] public section

/-! A full negative profile permits at most one nonterminal shift per
radius. This yields the two families with only endpoint shifts. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {a r : Ray}

def stops (S : Table) (j : ℕ) (x : ℝ) : Finset Ray :=
  (S.ray j).filter fun y => y.1 = x

def pairW (w : ℝ) : Finset Ray := {(w,false),(w,true)}

namespace Profile
variable (H : Profile S d F)

include H

theorem ray_bound (ha : a ∈ S.ray j) : 0 ≤ a.1 ∧ a.1 ≤ S.w :=
  H.bound j (false,a) ((mem_state ..).mpr ha)

theorem pair_eqn (j : ℕ) {z : ℝ} (hz : 0 ≤ z) (hw : z < S.w) :
    (∑ a ∈ S.ray j, F false (z - (S.w-a.1))) +
      (∑ a ∈ S.ray (j+d), F true (z - a.1)) = 2 := by
  have h := H.balance j false z hz hw
  rwa [state_sum] at h

theorem stops_eq (hf : Full S F true) (j : ℕ) :
    (stops S j S.w).card * F false 0 + (stops S (j+d) 0).card * 2 = 2 := by
  have h₀ : (∑ a ∈ S.ray j, F false (0 - (S.w-a.1))) =
      ∑ _a ∈ stops S j S.w, F false 0 := by
    rw [stops,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    rcases (H.ray_bound hx).2.eq_or_lt with e|e
    · rw [ite_eq_left e,e,sub_self,sub_self]
    · rw [ite_eq_right e.ne,H.neg _ _ (by linarith)]
  have h₁ : (∑ a ∈ S.ray (j+d), F true (0-a.1)) =
      ∑ _a ∈ stops S (j+d) 0, 2 := by
    rw [stops,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    rcases (H.ray_bound hx).1.eq_or_lt with e|e
    · rw [ite_eq_left e.symm,← e,sub_zero,hf 0 le_rfl H.pos]
    · rw [ite_eq_right e.ne',H.neg _ _ (by linarith)]
  have h := H.pair_eqn j (le_refl 0) H.pos
  simpa only [h₀,h₁,Finset.sum_const,smul_eq_mul] using h

theorem ray_unique (hf : Full S F true) (ha : a ∈ S.ray j) (hr : r ∈ S.ray j)
    (ha' : a.1 < S.w) (hr' : r.1 < S.w) : a = r := by
  let z := max a.1 r.1
  have hz : 0 ≤ z := (H.ray_bound ha).1.trans (le_max_left _ _)
  have hw : z < S.w := max_lt ha' hr'
  have hh (x : Ray) (hx : x ∈ S.ray j) (hx' : x.1 ≤ z) :
      cost S.w F true z (false,x) = 2 :=
    hf _ (sub_nonneg.mpr hx') (by change z-x.1 < S.w; linarith [(H.ray_bound hx).1])
  have h := H.unique hz hw ((mem_state S d j (false,a)).mpr ha)
    ((mem_state S d j (false,r)).mpr hr) (hh a ha (le_max_left _ _))
    ((hh r hr (le_max_right _ _)).trans_ne (by decide))
  exact congrArg Prod.snd h

theorem interior_impossible (hf : Full S F true) (hc : F false 0 = 1)
    (ha : a ∈ S.ray j) (h₀ : 0 < a.1) (h₁ : a.1 < S.w) : False := by
  let z := S.w-a.1
  have hz : 0 ≤ z := sub_nonneg.mpr h₁.le
  have hw : z < S.w := sub_lt_self _ h₀
  have her : (S.ray j).erase a = stops S j S.w := by
    ext x
    rw [Finset.mem_erase,stops,Finset.mem_filter]
    constructor
    · rintro ⟨hn,hx⟩
      exact ⟨hx,(H.ray_bound hx).2.eq_or_lt.resolve_right fun h => hn (H.ray_unique hf hx ha h h₁)⟩
    · rintro ⟨hx,he⟩
      exact ⟨fun h => h₁.ne (h ▸ he),hx⟩
  have hsum : (∑ x ∈ stops S j S.w, F false (z-(S.w-x.1))) =
      (stops S j S.w).card * F false z := by
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2,sub_self,sub_zero]
  have he : Even (∑ x ∈ S.ray (j+d), F true (z-x.1)) := by
    apply Finset.even_sum
    intro x hx
    rcases lt_or_ge (z-x.1) 0 with h|h
    · rw [H.neg _ _ h]; exact ⟨0,rfl⟩
    · rw [hf _ h (by linarith [(H.ray_bound hx).1])]
      exact even_two
  have h₂ := H.stops_eq hf j
  rw [hc,mul_one] at h₂
  have hs : Even ((stops S j S.w).card * F false z) := by
    have : Even (stops S j S.w).card := by rw [Nat.even_iff]; omega
    exact this.mul_right _
  have h := H.pair_eqn j hz hw
  rw [← Finset.add_sum_erase _ _ ha,her,hsum,show z-(S.w-a.1)=0 by unfold z; ring,hc] at h
  rw [Nat.even_iff] at he hs
  omega

theorem ray_decomp (hf : Full S F true) (hc : F false 0 = 1) (j : ℕ) :
    S.ray j = stops S j 0 ∪ stops S j S.w := by
  ext x
  simp only [stops,Finset.mem_union,Finset.mem_filter,← and_or_left]
  exact ⟨fun hx => ⟨hx,or_iff_not_imp_left.mpr fun he =>
    (H.ray_bound hx).2.eq_or_lt.resolve_right
      (H.interior_impossible hf hc hx ((H.ray_bound hx).1.lt_of_ne (Ne.symm he)))⟩,And.left⟩

end Profile
end Poly.Lift.Restrict
