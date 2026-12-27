module
public import Hepta.Partner
public import Hepta.Pairing

@[expose] public section
noncomputable section
namespace Hepta
open Function Set Complex
namespace Rot

variable {L : Layout 7} {u : Fin 5 → Circle} {t : Fin 5 → ℂ}

theorem restrict_kernel (h : L.realizes (D u t)) :
    ∃ a : Circle → ℂ, HasFiniteSupport a ∧ a ≠ 0 ∧ Null u a := by
  obtain ⟨f,hf,hn,he⟩ := L.angular_kernel h
  obtain ⟨⟨b,x⟩,hx⟩ := Function.ne_iff.mp hn
  cases b
  · let j := fun y : Circle => (false,y)
    have hj : Injective j := fun _ _ h' => congrArg Prod.snd h'
    exact ⟨f ∘ j,hf.comp_of_injective hj,fun e => hx (congrFun e x),fun y => he (false,y)⟩
  · let j := fun y : Circle => (true,y⁻¹)
    have hj : Injective j := fun _ _ h' => inv_injective (congrArg Prod.snd h')
    refine ⟨f ∘ j,hf.comp_of_injective hj,?_,fun y => ?_⟩
    · intro e
      exact hx (by simpa only [j,comp_apply,inv_inv,Pi.zero_apply] using congrFun e x⁻¹)
    · simp only [comp_apply,j,mul_inv]
      exact he (true,y⁻¹)

/-- A regular heptagon cannot be dissected into five direct copies. -/
theorem impossible (h : L.realizes (D u t)) : False := by
  obtain ⟨a,ha,hn,he⟩ := restrict_kernel h
  obtain ⟨g,hl,hg,_⟩ := seventh_kernel (O := False) ha hn he False.elim
  have h₁ := first_pair h hg
  have h₂ := second_pair h hg
  rw [← h₁,← two_mul] at h₂
  exact hl ((mul_eq_zero.mp h₂).resolve_left (by norm_num))

end Rot
namespace Layout

/-- Change the prototype by one isometry. All five placed subsets remain fixed. -/
def rebase {n : ℕ} (L : Layout n) (a : Iso) : Layout n := by
  let g := fun i => a.symm.trans (L.f i)
  have e (i) : g i '' (a '' L.P) = L.f i '' L.P := by simp [g,image_image]
  refine ⟨a '' L.P,g,L.shape.image a,?_,?_,?_⟩
  · rw [← iso_int]; exact L.thick.image _
  · simp_rw [e]; exact L.cover
  · intro i j h; rw [e,e]; exact L.apart h

@[simp] theorem rebase_part {n : ℕ} (L : Layout n) (a : Iso) (i : Fin 5) :
    (L.rebase a).part i = L.part i := by simp [part,rebase,image_image]

variable (L : Layout 7)

theorem no_direct (u : Fin 5 → Circle) (t : Fin 5 → ℂ) :
    ¬ ∀ i, L.part i = shift (t i) (turn (u i) L.P) :=
  fun h => Rot.impossible (L := L) (u := u) (t := t) h

theorem both_signs {g : Fin 5 → Placement} (h : L.realizes g) :
    (∃ i, (g i).rev = false) ∧ (∃ j, (g j).rev = true) := by
  constructor
  · by_contra! hn
    apply (L.rebase conjLIE.toIsometryEquiv).no_direct (fun i => (g i).u) (fun i => (g i).t)
    intro i
    rw [rebase_part,h i,Placement.image,reflect,ite_eq_left (by simpa using hn i)]
    rfl
  · by_contra! hn
    apply L.no_direct (fun i => (g i).u) (fun i => (g i).t)
    intro i
    rw [h i,Placement.image,reflect,ite_eq_right (hn i)]

/-- No reverse isometry can carry the prototype onto itself. -/
theorem no_flip (v : Circle) (s : ℂ) : flip L.P ≠ shift s (turn v L.P) := by
  intro e
  obtain ⟨g,hg⟩ := L.choose_placements
  let u := fun i => if (g i).rev then (g i).u * v else (g i).u
  let t := fun i => if (g i).rev then (g i).t + (g i).u * s else (g i).t
  apply L.no_direct u t
  intro i
  rw [hg i, Placement.image,reflect]
  dsimp only [u,t]
  split
  · rw [e,turn_shift,turn_turn,shift_shift]
  · rfl

theorem no_reverse_symmetry (v : Circle) (s : ℂ) :
    shift s (turn v (flip L.P)) ≠ L.P := by
  intro h
  apply L.no_flip v⁻¹ (-((v⁻¹:Circle):ℂ)*s)
  have e := congrArg (fun Q => shift (-((v⁻¹:Circle):ℂ)*s) (turn v⁻¹ Q)) h
  simpa [turn_shift] using e

end Layout
end Hepta
