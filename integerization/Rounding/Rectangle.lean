module

public import Rounding.ThickBox

/-! The rectangular version of Lemma D. Each side length is independent,
and the thickening is the actual Minkowski sum with the lattice cube. -/

@[expose] public section
noncomputable section
namespace Rounding.Charts
open Graph
open scoped Pointwise Classical
variable {V E : Type} {G : Graph V E} {d B : ℕ}

private theorem next_mem {a b x y : Grid d} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    Cut.point x y 1 ∈ Set.Icc a b := by
  constructor <;> intro i <;>
    have h₁ : a i ≤ x i := hx.1 i <;> have h₂ : x i ≤ b i := hx.2 i <;>
    have h₃ : a i ≤ y i := hy.1 i <;> have h₄ : y i ≤ b i := hy.2 i <;>
    simp only [Cut.point,Cut.progress,Pi.add_apply,Pi.sub_apply] <;> omega

private theorem near_mem {a b x y : Grid d} {r : ℕ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ box x r) : y ∈ Set.Icc a b + (box (0 : Grid d) r : Set (Grid d)) := by
  refine ⟨x,hx,y-x,?_,add_sub_cancel _ _⟩
  change y-x ∈ box 0 r
  simpa only [mem_box,Pi.sub_apply,Pi.zero_apply,sub_zero] using hy

variable (C : Charts G d B)

/-- In a rectangle with integer corners a,b, even a zero side length
is allowed. Both endpoints of every step stay in its B² thickening. -/
theorem thick_rectangle (c : V) (a b : Grid d) (x y : V)
    (hx : C.π c x ∈ Set.Icc a b) (hy : C.π c y ∈ Set.Icc a b) :
    let U := Set.Icc a b + (box (0 : Grid d) (B^2) : Set (Grid d))
    let m := Finset.univ.sup fun i => (b i - a i).natAbs
    ∃ p, G.Trip x y p ∧ p.length ≤ B * max 1 m ∧
      ∀ e ∈ traceSet p, C.π c (G.src e) ∈ U ∧ C.π c (G.dst e) ∈ U := by
  let U := Set.Icc a b + (box (0 : Grid d) (B^2) : Set (Grid d))
  have aux (m : ℕ) (v : V) (hv : C.π c v ∈ Set.Icc a b)
      (hm : C.π c y ∈ box (C.π c v) m) :
      ∃ p, G.Trip v y p ∧ p.length ≤ B * max 1 m ∧
        ∀ e ∈ traceSet p, C.π c (G.src e) ∈ U ∧ C.π c (G.dst e) ∈ U := by
    induction m generalizing v with
    | zero =>
      obtain ⟨p,hp,hb,ht⟩ := C.short_trip c v y
        (mem_box.mpr fun i => (mem_box.mp hm i).trans (by decide))
      exact ⟨p,hp,by simpa, fun e he =>
        ⟨near_mem hv (ht e he).1,near_mem hv (ht e he).2⟩⟩
    | succ m ih =>
      by_cases h : m = 0
      · subst m
        obtain ⟨p,hp,hb,ht⟩ := C.short_trip c v y hm
        exact ⟨p,hp,by simpa,fun e he =>
          ⟨near_mem hv (ht e he).1,near_mem hv (ht e he).2⟩⟩
      obtain ⟨u,hu⟩ := C.onto c (Cut.point (C.π c v) (C.π c y) 1)
      obtain ⟨p,hp,hb,ht⟩ := C.short_trip c v u (by
        rw [hu]
        simpa only [Cut.start] using Cut.step (C.π c v) (C.π c y) 0)
      have hnear : C.π c y ∈ box (C.π c u) m := by
        rw [hu,mem_box]
        intro i
        have hi := mem_box.mp hm i
        simp only [Cut.point,Cut.progress,Pi.add_apply,Pi.sub_apply,abs_le] at *
        omega
      obtain ⟨q,hq,hb',ht'⟩ := ih u (by rw [hu]; exact next_mem hv hy) hnear
      refine ⟨p ++ q,hp.append hq,?_,?_⟩
      · rw [max_eq_right (Nat.pos_of_ne_zero h)] at hb'
        rw [List.length_append,max_eq_right (Nat.succ_pos _),Nat.mul_succ,add_comm (B*m)]
        exact Nat.add_le_add hb hb'
      · intro e he
        rw [trace_append,Finset.mem_union] at he
        exact he.elim (fun h' => ⟨near_mem hv (ht e h').1,near_mem hv (ht e h').2⟩) (ht' e)
  refine aux _ x hx (mem_box.mpr fun i => ?_)
  have hi := Finset.le_sup (f := fun j => (b j - a j).natAbs) (Finset.mem_univ i)
  have h₁ : a i ≤ C.π c x i := hx.1 i
  have h₂ : C.π c x i ≤ b i := hx.2 i
  have h₃ : a i ≤ C.π c y i := hy.1 i
  have h₄ : C.π c y i ≤ b i := hy.2 i
  rw [abs_le]
  omega

end Rounding.Charts
