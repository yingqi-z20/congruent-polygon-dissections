module

public import Poly.SectorProfile

@[expose] public section

/-! Global reversal of signs preserves the terminal delays. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d k : ℕ} {A : Fin k → Move} {lo hi : ℝ} {s o : Bool}

def rev (w : ℝ) (a : RealActor) : RealActor := (!a.1,w-a.2.1,a.2.2)

theorem rev_rev (w : ℝ) (a : RealActor) : rev w (rev w a) = a := by
  simp [rev]

theorem mem_state (S : Table) (d j : ℕ) (a : RealActor) :
    a ∈ S.state d j ↔ a.2 ∈ S.ray (j + if a.1 then d else 0) := by
  rcases a with ⟨b,r⟩
  cases b <;> simp [Table.state]

theorem mem_table (d : ℕ) (A : Fin k → Move) (lo hi : ℝ) (s o : Bool) (j : ℕ)
    (a : RealActor) :
    a ∈ (table d A lo hi s o).state d j ↔
      ∃ i, normTurn d s (A i) ≡ j + (if a.1 then d else 0) [MOD 2*d] ∧
        normRay lo hi s o (A i) = a.2 := by
  simp only [mem_state,table,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem rev_mem (d : ℕ) (A : Fin k → Move) (lo hi : ℝ) (s o : Bool) (j : ℕ)
    (a : RealActor) :
    a ∈ (table d A lo hi s o).state d j →
      rev (hi-lo) a ∈ (table d A lo hi (!s) o).state d j := by
  rw [mem_table,mem_table]
  rcases a with ⟨b,r⟩
  rintro ⟨i,h,rfl⟩
  refine ⟨i,?_,?_⟩
  · cases s <;> cases b <;> simp [normTurn,rev] at h ⊢
    · exact h.add_right _
    · have hh := h.add_right d
      rwa [show j+d+d = j+2*d by omega,Nat.modEq_add_modulus_iff] at hh
    · have hh := h.add_right d
      rw [show (A i).turn+d+d = (A i).turn+2*d by omega] at hh
      exact (Nat.modEq_add_modulus_iff.mp hh.symm).symm
    · exact Nat.ModEq.add_right_cancel' _ h
  · cases s <;> simp [normRay,rev]

theorem rev_state (d : ℕ) (A : Fin k → Move) (lo hi : ℝ) (s o : Bool) (j : ℕ) :
    (table d A lo hi (!s) o).state d j =
      ((table d A lo hi s o).state d j).image (rev (hi-lo)) := by
  ext a
  rw [Finset.mem_image]
  constructor
  · intro ha
    refine ⟨rev (hi-lo) a,?_,rev_rev _ _⟩
    simpa only [Bool.not_not] using rev_mem d A lo hi (!s) o j a ha
  · rintro ⟨b,hb,rfl⟩
    exact rev_mem d A lo hi s o j b hb

theorem Profile.reverse {F : Bool → ℝ → ℕ} (H : Profile (table d A lo hi s o) d F) :
    Profile (table d A lo hi (!s) o) d (fun b => F (!b)) := by
  have he (j : ℕ) : ((table d A lo hi (!s) o).state d j).card =
      ((table d A lo hi s o).state d j).card := by
    rw [rev_state,Finset.card_image_of_injective _ (Function.LeftInverse.injective (rev_rev _))]
  refine ⟨H.pos,H.half,?_,table_period d A _ _ _ _,?_,?_,?_,fun _ => H.small _,
    fun _ => H.neg _,?_⟩
  · intro j a ha
    rw [rev_state] at ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    have hh := H.bound j _ hr
    change 0 ≤ r.2.1 ∧ r.2.1 ≤ hi-lo at hh
    change 0 ≤ hi-lo-r.2.1 ∧ hi-lo-r.2.1 ≤ hi-lo
    constructor <;> linarith
  · simp only [he]
    exact H.low
  · simp only [he]
    exact H.high
  · simp only [he]
    exact H.extra
  · intro j b z hz hw
    rw [rev_state,Finset.sum_image (Function.LeftInverse.injective (rev_rev _)).injOn]
    refine Eq.trans (Finset.sum_congr rfl ?_) (H.balance j b z hz hw)
    intro a _
    rcases a with ⟨c,r⟩
    cases b <;> cases c <;> simp [cost,delay,rev,table]

end Poly.Lift.Restrict
