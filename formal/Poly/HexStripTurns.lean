module

public import Poly.HexStripWord

@[expose] public section

/-! Integrality of actual bends and endpoints of the trace. A local
crossing supplies two congruences. Two distinct crossing directions
at a bend, together with the fixed sweep coordinate, determine a full
lattice point. At a perpendicular initial or final leg one extra
coordinate comes from the nearest bend. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta HexArrows

variable {k m : ℕ} (R : Rows 4 k m)

theorem leg_ne (s : Fin k) (l : Fin m) : R.axis s ≠ R.A.V (s,l) := by
  rw [← R.hu s l]
  exact R.A.distinct _

theorem offset_ne (l : Fin m) : R.offset l ≠ 0 := by
  let s : Fin k := ⟨0,R.hk⟩
  intro h
  have e := R.hv s l
  rw [h,neg_zero,ite_self] at e
  exact R.leg_ne s l (sub_eq_zero.mp e).symm

theorem perp_leg (s : Fin k) : ∃ l, R.A.V (s,l) = R.axis s + 2 := by
  by_contra! h
  have he := R.perp_amount s
  simp only [amount,h,↓reduceIte,Finset.sum_const_zero] at he
  exact (R.span_pos (r := 2) (by decide) (by decide)).ne he

theorem adj_leg (s : Fin k) : ∃ l, R.A.V (s,l) ≠ R.axis s + 2 := by
  by_contra! h
  have he := R.adj_amount s
  have h₁ := (show ∀ i : Dir, i+2 ≠ i+1 by decide) (R.axis s)
  have h₃ := (show ∀ i : Dir, i+2 ≠ i-1 by decide) (R.axis s)
  simp only [amount,h,h₁,h₃,↓reduceIte,Finset.sum_const_zero,add_zero] at he
  exact (mul_pos (show (0:ℝ) < 2 by norm_num)
    (R.span_pos (r := 2) (by decide) (by decide))).ne he

include R in
theorem two_legs : 2 ≤ m := by
  let s : Fin k := ⟨0,R.hk⟩
  obtain ⟨l,h⟩ := R.perp_leg s
  obtain ⟨r,e⟩ := R.adj_leg s
  by_contra! ht
  exact e ((show l = r from Fin.ext (by omega)) ▸ h)

def Reduced : Prop := ∀ s l (hl : l+1 < m),
  R.A.V (s,⟨l,by omega⟩) ≠ R.A.V (s,⟨l+1,hl⟩)

def Valid (G : AddSubgroup ℝ) (z : ℂ) (i : Dir) : Prop :=
  R.X z (i+2) ∈ G ∧ R.signedSum z i ∈ G

variable {R} {G : AddSubgroup ℝ} {z : ℂ} {i j c : Dir}

namespace Valid

theorem pair (h : R.Valid G z i) : R.X z (i+1) ∈ G ↔ R.X z (i-1) ∈ G := by
  rw [← sign_mem G i (i+1) (R.X z (i+1)),← sign_mem G i (i-1) (R.X z (i-1))]
  exact ⟨fun he => (G.add_mem_cancel_left he).mp h.2,
    fun he => (G.add_mem_cancel_right he).mp h.2⟩

theorem rest (h : R.Valid G z i) (hc : c ≠ i) (hd : c ≠ i+2)
    (he : R.X z c ∈ G) : ∀ j, j ≠ i → R.X z j ∈ G := by
  have cases (u : Dir) (hu : u ≠ i) (hu' : u ≠ i+2) : u = i+1 ∨ u = i-1 :=
    (show ∀ i u : Dir, u ≠ i → u ≠ i+2 → u = i+1 ∨ u = i-1 by decide) i u hu hu'
  have ht : R.X z (i+1) ∈ G := by
    rcases cases c hc hd with rfl | rfl
    · exact he
    · exact h.pair.mpr he
  intro a ha
  by_cases h₂ : a = i+2
  · exact h₂ ▸ h.1
  rcases cases a ha h₂ with rfl | rfl
  · exact ht
  · exact h.pair.mp ht

theorem all (hi : R.Valid G z i) (hj : R.Valid G z j) (hij : i ≠ j)
    (other : j = i+2 → ∃ c, c ≠ i ∧ c ≠ j ∧ R.X z c ∈ G) :
    ∀ a, R.X z a ∈ G := by
  by_cases h : j = i+2
  · obtain ⟨u,hu,hv,he⟩ := other h
    intro a
    by_cases ha : a = i
    · have e : j+2 = a := by rw [h,ha]; exact (show ∀ i : Dir, i+2+2 = i by decide) i
      exact e ▸ hj.1
    exact hi.rest hu (h ▸ hv) he a ha
  have ht : j+2 ≠ i := (show ∀ i j : Dir, j ≠ i+2 → j+2 ≠ i by decide) i j h
  intro a
  by_cases ha : a = i
  · exact ha ▸ hj.rest (Ne.symm h) (by simpa using hij) hi.1 i hij
  exact hi.rest ht (by simpa using hij.symm) hj.1 a ha

end Valid

namespace PerpData
variable (D : R.PerpData)

theorem valid_ends (s : Fin k) :
    R.Valid (grid D.M) (R.base s) (R.axis s) ∧ R.Valid (grid D.M) (R.tipEnd s) (R.axis s) := by
  obtain ⟨h,e⟩ := D.sections (R.axis s)
  exact ⟨⟨h.base rfl,e.base rfl⟩,⟨(h.along s rfl).2.1.mpr (h.base rfl),
    (e.along s rfl).2.1.mpr (e.base rfl)⟩⟩

theorem valid_leg (s : Fin k) (l : Fin m) :
    R.Valid (grid D.M) (R.T.p (s,l)) (R.A.V (s,l)) ∧
    R.Valid (grid D.M) (R.T.p (s,l) + R.T.v (s,l)) (R.A.V (s,l)) := by
  obtain ⟨h,e⟩ := D.sections (R.A.V (s,l))
  exact ⟨⟨h.leg_start rfl,e.leg_start rfl⟩,
    ⟨(h.across s l rfl).1.mpr (h.leg_start rfl),
     (e.across s l rfl).1.mpr (e.leg_start rfl)⟩⟩

theorem axis_mem (s : Fin k) (l : Fin m) :
    R.X (R.T.p (s,l)) (R.axis s) ∈ grid D.M := by
  obtain ⟨r,hr⟩ := R.perp_leg s
  have h := (D.valid_leg s r).1.1
  rw [hr,(show ∀ i : Dir, i+2+2 = i by decide) (R.axis s)] at h
  unfold X Paving.lift at *
  rwa [R.fixed,← R.fixed s r]

theorem turn (red : R.Reduced) (s : Fin k) (l : ℕ) (hl : l+1 < m) :
    ∀ j, R.X (R.T.p (s,⟨l+1,hl⟩)) j ∈ grid D.M := by
  let t : Fin m := ⟨l,by omega⟩
  let r : Fin m := ⟨l+1,hl⟩
  have h := (D.valid_leg s t).2
  rw [← show R.T.p (s,r) = R.T.p (s,t) + R.T.v (s,t) from R.link s l hl] at h
  exact h.all (D.valid_leg s r).1 (red s l hl)
    (fun _ => ⟨R.axis s,R.leg_ne s t,R.leg_ne s r,D.axis_mem s r⟩)

theorem first_mem (red : R.Reduced) (s : Fin k) : ∀ j, R.X (R.base s) j ∈ grid D.M := by
  apply (D.valid_ends s).1.all (D.valid_leg s R.first).1 (R.leg_ne _ _)
  intro h
  have hj := (show ∀ i : Dir, i+1 ≠ i ∧ i+1 ≠ i+2 by decide) (R.axis s)
  refine ⟨R.axis s + 1,hj.1,h ▸ hj.2,?_⟩
  have ht := D.turn red s 0 R.two_legs (R.axis s + 1)
  change (R.T.coord R.hn _).F _ ∈ grid D.M at ht
  rw [R.link s 0 R.two_legs,Paving.Coord.snd,R.A.delta_v R.hn,
    show R.A.V (s,⟨0,by have := R.hm; omega⟩) = _ from h,ite_eq_right hj.2,add_zero] at ht
  exact ht

theorem vertices (red : R.Reduced) (s : Fin k) (l : Fin m) :
    ∀ j, R.X (R.T.p (s,l)) j ∈ grid D.M := by
  obtain ⟨l,hl⟩ := l
  cases l with
  | zero => exact D.first_mem red s
  | succ l => exact D.turn red s l hl

theorem end_mem (red : R.Reduced) (s : Fin k) : ∀ j, R.X (R.tipEnd s) j ∈ grid D.M := by
  apply (D.valid_ends s).2.all (D.valid_leg s R.last).2 (R.leg_ne _ _)
  intro h
  have hj := (show ∀ i : Dir, i+1 ≠ i ∧ i+1 ≠ i+2 by decide) (R.axis s)
  refine ⟨R.axis s + 1,hj.1,h ▸ hj.2,?_⟩
  unfold X Paving.lift tipEnd
  rw [Paving.Coord.snd,R.A.delta_v R.hn,h,ite_eq_right hj.2,add_zero]
  exact D.vertices red s R.last _

end PerpData
end Poly.HexStrip.Rows
