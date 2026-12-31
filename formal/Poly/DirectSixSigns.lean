/- The interpretation of placement signs adapts
   ../../heptagon5/formal/Hepta/{Direct,Equation}.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.DirectSixAssemble

@[expose] public section

/-! Both orientations must occur, and no orientation-reversing
isometry can preserve the prototype. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Complex Set Modes
open scoped ComplexConjugate

variable {n : ℕ}

theorem placements (D : Dissection n 6) :
    ∃ g : Fin 6 → Placement, (∀ i, D.part i = (g i).image D.P) ∧
      ∀ i z, D.f i z = (g i).t + (g i).u * (if (g i).rev then conj z else z) := by
  choose u b h using (fun i => iso_form (D.f i))
  refine ⟨fun i => ⟨b i,u i,D.f i 0⟩,fun i => ?_,h⟩
  cases hb : b i <;> simp only [Dissection.part, Placement.image, shift,turn,reflect,Hepta.flip,
    image_image,hb,eq_self,Bool.false_eq_true,ite_false,ite_true] <;>
    exact congrArg (fun f => f '' D.P) (funext (by simpa [hb] using h i))

variable (hE : Exceptional n) (hT : Triangles) (c30 : Case30) (c60 : Case60)
  (D : Dissection n 6) (hn : 5≤n) (ho : Odd n) (h3 : ¬3∣n)

include hE hT c30 c60 hn ho h3

theorem both_signs {g : Fin 6 → Placement} (h : ∀ i, D.part i = (g i).image D.P) :
    (∃ i, (g i).rev = false) ∧ (∃ j, (g j).rev = true) := by
  constructor
  · by_contra! hr
    apply no_direct_image hE hT c30 c60 D hn ho h3 conjLIE.toIsometryEquiv
      (fun i => (g i).u) (fun i => (g i).t)
    intro i
    rw [h i,Placement.image,reflect,ite_eq_left (by simpa using hr i)]
    rfl
  · by_contra! hr
    apply no_direct hE hT c30 c60 D hn ho h3 (fun i => (g i).u) (fun i => (g i).t)
    intro i
    rw [h i,Placement.image,reflect,ite_eq_right (hr i)]

theorem both_placements :
    (∃ (i : Fin 6) (u : Circle) (t : ℂ), ∀ z, D.f i z = (u:ℂ) * z + t) ∧
    (∃ (j : Fin 6) (v : Circle) (s : ℂ), ∀ z, D.f j z = (v:ℂ) * conj z + s) := by
  obtain ⟨g,hg,hf⟩ := placements D
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both_signs hE hT c30 c60 D hn ho h3 hg
  exact ⟨⟨i,(g i).u,(g i).t,fun z => by rw [hf,hi,ite_eq_right (by decide),add_comm]⟩,
    ⟨j,(g j).u,(g j).t,fun z => by rw [hf,hj,ite_eq_left rfl,add_comm]⟩⟩

theorem no_flip (v : Circle) (s : ℂ) : flip D.P ≠ shift s (turn v D.P) := by
  intro e
  obtain ⟨g,hg,_⟩ := placements D
  let u := fun i => if (g i).rev then (g i).u * v else (g i).u
  let t := fun i => if (g i).rev then (g i).t + (g i).u * s else (g i).t
  apply no_direct hE hT c30 c60 D hn ho h3 u t
  intro i
  rw [hg i,Placement.image,reflect]
  dsimp only [u,t]
  split
  · rw [e,turn_shift,turn_turn,shift_shift]
  · rfl

theorem no_reverse_symmetry (v : Circle) (s : ℂ) :
    shift s (turn v (flip D.P)) ≠ D.P := by
  intro h
  apply no_flip hE hT c30 c60 D hn ho h3 v⁻¹ (-((v⁻¹:Circle):ℂ)*s)
  have e := congrArg (fun Q => shift (-((v⁻¹:Circle):ℂ)*s) (turn v⁻¹ Q)) h
  simpa [turn_shift] using e

end Poly.DirectSix
