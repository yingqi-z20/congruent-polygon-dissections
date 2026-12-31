module

public import Poly.BoardsMesh
public import Poly.Fundamental

@[expose] public section

/-! A triangular grid in arbitrary affine coordinates. The h² triangles
are indexed by the h × h square. Reflecting the complementary lattice
points across the center indexes the inverted triangles. To recover whole
triangles from the sector mesh we put the two median halves back together. -/

noncomputable section
namespace Poly.TriGrid
open Set Hepta Boards

abbrev Index (h : ℕ) := Fin h × Fin h

variable {h : ℕ}

def key (i : Index h) (_ : Unit) : Key :=
  if i.1.val + i.2.val < h then ⟨false,i.1.val,i.2.val⟩
  else ⟨true,(h:ℤ)-1-i.1.val,(h:ℤ)-1-i.2.val⟩

theorem fits (i : Index h) : (key i ()).Fits h := by
  unfold key
  split <;> simp only [Key.Fits,Bool.false_eq_true,↓reduceIte] <;>
    exact ⟨by omega,by omega,by omega⟩

private theorem key_inj {i j : Index h} (he : key i () = key j ()) : i = j := by
  unfold key at he
  split at he <;> split at he <;> simp only [Key.mk.injEq] at he <;>
    obtain ⟨h₀,h₁,h₂⟩ := he <;> first | contradiction | (apply Prod.ext <;> apply Fin.ext <;> omega)

private theorem key_surj {q : Key} (hq : q.Fits h) : ∃ i : Index h, key i () = q := by
  rcases q with ⟨b,x,y⟩
  cases b <;> simp only [Key.Fits,Bool.false_eq_true,↓reduceIte] at hq
  · refine ⟨(⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩),?_⟩
    unfold key
    rw [ite_eq_left (by dsimp; omega)]
    simp only [Key.mk.injEq]
    exact ⟨trivial,by omega,by omega⟩
  · refine ⟨(⟨((h:ℤ)-1-x).toNat,by omega⟩,⟨((h:ℤ)-1-y).toNat,by omega⟩),?_⟩
    unfold key
    rw [ite_eq_right (by dsimp; omega)]
    simp only [Key.mk.injEq]
    exact ⟨trivial,by omega,by omega⟩

theorem packed (h : ℕ) : Packed h (@key h) := by
  refine ⟨fun i _ => fits i,fun q => ⟨fun hq => ?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := key_surj hq
    exact ⟨(i,()),hi,fun ⟨j,_⟩ hj => Prod.ext (key_inj (hj.trans hi.symm)) rfl⟩
  · rintro ⟨⟨i,_⟩,he,_⟩
    rw [← he]
    exact fits i

private theorem key_swap (i : Index h) :
    key i.swap () = ⟨(key i ()).upper,(key i ()).y,(key i ()).x⟩ := by
  simp only [key,Prod.fst_swap,Prod.snd_swap,add_comm i.2.val]
  split <;> rfl

/-- Position of a point in the reference triangle, on the lower or
inverted half of a lattice square. -/
def pos (h : ℕ) (q : Key) (p : XY) : XY :=
  if q.upper then (((q.x:ℝ)+1-p.1)/h,((q.y:ℝ)+1-p.2)/h)
  else (((q.x:ℝ)+p.1)/h,((q.y:ℝ)+p.2)/h)

private def halfMap (b : Bool) (p : XY) := if b then (smallMap false p).swap else smallMap false p

private theorem halfMap_face (b : Bool) : halfMap b '' base = Fundamental.face b := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨p,⟨hx,hy,hs⟩,he⟩
    cases b <;> simp [halfMap,smallMap_lower,Fundamental.face,Fan.half] at he ⊢ <;>
      exact ⟨by linarith,by linarith,by linarith⟩
  · intro h
    cases b <;> simp [Fundamental.face,Fan.half] at h
    · refine ⟨(x-y,2*y),⟨?_,?_,?_⟩,?_⟩ <;>
        simp [halfMap,smallMap_lower] <;> linarith
    · refine ⟨(y-x,2*x),⟨?_,?_,?_⟩,?_⟩ <;>
        simp [halfMap,smallMap_lower] <;> linarith

private theorem halves (u : Bool) :
    (⋃ b : Bool, halfMap (b != u) '' base) = base := by
  simp_rw [halfMap_face]
  have h : (⋃ b : Bool, Fundamental.face b) = base := Fundamental.face_cover
  have hs : Function.Surjective (fun b => b != u) := by
    intro b
    exact ⟨b != u,by cases b <;> cases u <;> rfl⟩
  exact (hs.iUnion_comp Fundamental.face).trans h

private def pairIndex (h : ℕ) : Index h × Bool ≃ Index h × Unit × Bool where
  toFun p := (if p.2 then p.1.swap else p.1,(),p.2)
  invFun p := (if p.2.2 then p.1.swap else p.1,p.2.2)
  left_inv p := by rcases p with ⟨i,b⟩; cases b <;> rfl
  right_inv p := by rcases p with ⟨i,_,b⟩; cases b <;> rfl

private theorem locate_eq (g : Index h) (b : Bool) (p : XY) :
    let q := key (if b then g.swap else g) ()
    Mesh.locate h q b (smallMap q.upper p) =
      pos h (key g ()) (halfMap (b != (key g ()).upper) p) := by
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,key_swap,Mesh.locate,pos,halfMap]
  all_goals
    cases e : (key g ()).upper <;> simp [smallMap_lower, smallMap_upper]
    constructor <;> ring

private def halfAtom (e : XY ≃ᵃ[ℝ] ℂ) (g : Index h) (b : Bool) :=
  e '' (pos h (key g ()) '' (halfMap (b != (key g ()).upper) '' base))

/-- The sector theorem is transported to an arbitrary triangle by an
affine equivalence. Thus the sector angle is irrelevant to the grid. -/
theorem grid (h : ℕ) [NeZero h] (e : XY ≃ᵃ[ℝ] ℂ) :
    Tiling (e '' base) (fun g : Index h => e '' (pos h (key g ()) '' base)) := by
  let hn : 3 ≤ 3 := le_rfl
  let i : Fin 3 := 0
  let u := ((secEquiv hn i).toHomeomorph.symm.trans e.toContinuousAffineEquiv.toHomeomorph)
  have hu (p : XY) : u (secEquiv hn i p) = e p := by
    change e ((secEquiv hn i).symm (secEquiv hn i p)) = e p
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hsec : u '' sec 3 i = e '' base := by
    rw [← sec_image hn i,image_image]
    simp_rw [hu]
    rfl
  let A := fun (g : Index h) (b : Bool) =>
    u '' Mesh.atom h key hn i (pairIndex h (g,b))
  have ht : Tiling (u '' sec 3 i) (fun p : Index h × Bool => A p.1 p.2) :=
    ((Mesh.atom_tiling h key (packed h) hn i).homeo u).reindex (pairIndex h)
  have hg := ht.group (B := A) fun g b =>
    u.isClosedMap _ (Mesh.atom_cell h key hn i (pairIndex h (g,b))).body.closed
  have hA (g : Index h) (b : Bool) : A g b = halfAtom e g b := by
    simp only [A,Mesh.atom,Mesh.tile,halfAtom,image_image,Mesh.place_apply,hu]
    apply image_congr
    intro p _
    exact congrArg e (locate_eq g b p)
  have hG (g : Index h) : (⋃ b, A g b) = e '' (pos h (key g ()) '' base) := by
    simp_rw [hA,halfAtom]
    rw [← image_iUnion,← image_iUnion,halves]
  simp_rw [hsec,hG] at hg
  exact hg

end Poly.TriGrid
