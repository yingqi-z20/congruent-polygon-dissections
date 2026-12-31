module

public import Poly.SectorState

@[expose] public section

/-! Reindex the given motions by their radius. The action table is
a set at each radius since a duplicated motion would place a whole open
subset of the piece twice. -/
noncomputable section
namespace Poly.Lift.Restrict

open Set Hepta
open scoped Classical
variable {d k : ℕ} {T : Template} {A : Fin k → Move}

theorem moves_distinct (hd : 2 ≤ d) (ht : Tiles d T A) {i j : Fin k}
    (hr : (A i).turn ≡ (A j).turn [MOD 2*d]) (hf : (A i).flip = (A j).flip)
    (hs : (A i).shift = (A j).shift) : i = j := by
  have he : action (2*d) (A i) = action (2*d) (A j) := by
    apply IsometryEquiv.ext
    intro z
    rw [action_apply,action_apply,hf,hs,pow_eq_pow_of_modEq hr
      (root_primitive (by omega : 0 < 2*d)).pow_eq_one]
  have hth : (interior (piece (2*d) T)).Nonempty := by
    have hz := sec_origin_mem (by omega : 3 ≤ 2*d)
    rw [← ht.cover] at hz
    obtain ⟨_,z,hz,-⟩ := mem_iUnion.mp hz
    obtain ⟨K,_,hk,he⟩ := piece_region (by omega : 3 ≤ 2*d) T
    rw [he] at hz ⊢
    obtain ⟨C,hC,-⟩ := mem_sUnion.mp hz
    exact (hk C hC).thick.mono (interior_mono (subset_sUnion_of_mem hC))
  by_contra hne
  have h := ht.apart hne
  dsimp only at h
  rw [he, ← iso_int] at h
  obtain ⟨z,hz⟩ := hth.image (action (2*d) (A j))
  exact disjoint_left.mp h hz hz

def normTurn (d : ℕ) (sign : Bool) (m : Move) := m.turn + if sign then d else 0

def normRay (lo hi : ℝ) (sign orient : Bool) (m : Move) : Ray :=
  (if sign then hi - m.shift else m.shift - lo,m.flip ^^ orient)

theorem ray_sum {M : Type*} [AddCommMonoid M] (hd : 2 ≤ d) (ht : Tiles d T A)
    (lo hi : ℝ) (sign orient : Bool) (j : ℕ) (f : Ray → M) :
    ∑ a ∈ (table d A lo hi sign orient).ray j, f a =
      ∑ i, if normTurn d sign (A i) ≡ j [MOD 2*d] then f (normRay lo hi sign orient (A i))
        else 0 := by
  let J := Finset.univ.filter fun i => normTurn d sign (A i) ≡ j [MOD 2*d]
  let F (i) := normRay lo hi sign orient (A i)
  have h : InjOn F J := by
    intro x hx y hy hxy
    have h₁ : normTurn d sign (A x) ≡ j [MOD 2*d] := (Finset.mem_filter.mp hx).2
    have h₂ : normTurn d sign (A y) ≡ j [MOD 2*d] := (Finset.mem_filter.mp hy).2
    apply moves_distinct hd ht (Nat.ModEq.add_right_cancel' _ (h₁.trans h₂.symm))
    · exact Bool.xor_left_inj.mp (congrArg Prod.snd hxy)
    · have hh := congrArg Prod.fst hxy
      cases sign <;> simp [F,normRay] at hh <;> assumption
  change ∑ a ∈ J.image F, f a = _
  rw [Finset.sum_image h, ← Finset.sum_filter]

theorem state_sum {M : Type*} [AddCommMonoid M] (S : Table) (d j : ℕ) (f : RealActor → M) :
    ∑ a ∈ S.state d j, f a =
    (∑ a ∈ S.ray j, f (false,a)) + ∑ a ∈ S.ray (j+d), f (true,a) := by
  have h (b : Bool) : Function.Injective (Prod.mk (β := Ray) b) :=
    fun _ _ he => congrArg Prod.snd he
  unfold Table.state
  rw [Finset.sum_union,Finset.sum_image (h false).injOn,Finset.sum_image (h true).injOn]
  exact Finset.disjoint_left.mpr fun a ha hb => by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,h⟩ := Finset.mem_image.mp hb
    cases h

theorem split_mod (hd : 2 ≤ d) {x j : ℕ} (h : x ≡ j [MOD d]) :
    x ≡ j [MOD 2*d] ∨ x ≡ j+d [MOD 2*d] := by
  obtain ⟨b,hb,_⟩ := unique_layer (by omega : 0 < d) (by decide : 0 < 2) h.symm
  rw [mul_comm d 2] at hb
  fin_cases b
  · left; simpa using hb.symm
  · right; simpa using hb.symm

theorem mod_ne_add (hd : 2 ≤ d) {x j : ℕ} (h : x ≡ j [MOD 2*d]) :
    ¬ x ≡ j+d [MOD 2*d] := by
  intro h'
  have h₀ := Nat.add_modEq_left_iff.mp (h'.symm.trans h)
  have := Nat.le_of_dvd (by omega : 0 < d) h₀
  omega

theorem mod_turn (d : ℕ) (s : Bool) (m : Move) : normTurn d s m ≡ m.turn [MOD d] := by
  cases s <;> simp [normTurn,Nat.ModEq.refl]

theorem num_eq (hd : 2 ≤ d) (ht : Tiles d T A) (lo hi : ℝ) (sign orient : Bool)
    (j : ℕ) (b : Bool) :
    (table d A lo hi sign orient).num d j b =
      (Finset.univ.filter fun i => (A i).turn ≡ j [MOD d] ∧ ((A i).flip ^^ orient) = b).card := by
  simp only [Table.num,Finset.card_filter,state_sum,ray_sum hd ht,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := mod_turn d sign (A i)
  by_cases he : (A i).turn ≡ j [MOD d]
  · rcases split_mod hd (h.trans he) with h₀|h₁
    · simp [h₀,mod_ne_add hd h₀,he,normRay]
      by_cases hh : ((A i).flip ^^ orient) = b <;> simp [hh]
    · have h₀ : ¬ normTurn d sign (A i) ≡ j [MOD 2*d] := fun h => mod_ne_add hd h h₁
      simp [h₀,h₁,he,normRay]
      by_cases hh : ((A i).flip ^^ orient) = b <;> simp [hh]
  · have h₀ : ¬ normTurn d sign (A i) ≡ j [MOD 2*d] :=
      fun hh => he (h.symm.trans (hh.of_mul_left 2))
    have h₁ : ¬ normTurn d sign (A i) ≡ j+d [MOD 2*d] :=
      fun hh => he (h.symm.trans (Nat.modEq_add_modulus_iff.mp (hh.of_mul_left 2)))
    simp [h₀,h₁,he]

end Poly.Lift.Restrict
