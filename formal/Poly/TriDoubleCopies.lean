module

public import Poly.TriBoard

@[expose] public section

/-! Copy an entire board at several offsets. The pairing of the offsets
is allowed to depend on the arm, and the order is reversed for a negative arm.
This handles straight pieces in the paired rhombi as well as the independent
upward triangles in the 48-fold construction. -/
namespace Poly.TriBoard.Double
open Set
variable {m s : ℕ} {G J K : Type} {S : Set Point}

/-- Translate a finite board without changing the two direction labels. -/
def move (v : Point) (P : Piece) : Piece := ⟨v + P.c,P.ax⟩

theorem loc_move (v : Point) (P : Piece) (r : Spot m) :
    (move v P).loc r = v + P.loc r := by
  rcases r with _ | ⟨b,i⟩
  · rfl
  · exact add_assoc ..

def shifted (v : Point) (S : Set Point) := (fun z => v + z) '' S

theorem mem_shifted (v z : Point) :
    z ∈ shifted v S ↔ z - v ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro hz
    exact ⟨z-v,hz,add_sub_cancel ..⟩

theorem copies_cover (p : G → Piece) (hp : Cover m S p) (v : J → Point)
    (hd : Pairwise fun i j => Disjoint (shifted (v i) S) (shifted (v j) S)) :
    Cover m (⋃ j, shifted (v j) S) (fun a : J × G => move (v a.1) (p a.2)) := by
  constructor
  · rintro ⟨j,g⟩ r
    exact mem_iUnion.mpr ⟨j,_, hp.fits g r,(loc_move _ _ _).symm⟩
  · intro z hz
    obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨g,r,rfl⟩ := hp.onto _ hx
    exact ⟨(j,g),r,loc_move _ _ _⟩
  · rintro ⟨j,g⟩ ⟨k,h⟩ r t he
    dsimp only at he
    rw [loc_move,loc_move] at he
    have hj : j = k := by
      by_contra hne
      exact disjoint_left.mp (hd hne)
        (show v j + (p g).loc r ∈ shifted (v j) S from ⟨_,hp.fits g r,rfl⟩)
        ⟨_,hp.fits h t,he.symm⟩
    subst k
    obtain ⟨hg,hr⟩ := hp.inj (add_left_cancel he)
    exact ⟨Prod.ext rfl hg,hr⟩

private def pairIndex (e : G → Bool → K × Bool ≃ J) :
    ((G × Bool × K) × Bool) ≃ (J × G) × Bool where
  toFun x :=
    let (g,b,i) := x.1
    ((e g b (i,b ^^ x.2),g),b)
  invFun y :=
    let g := y.1.2
    let b := y.2
    let ib := (e g b).symm y.1.1
    ((g,b,ib.1),b ^^ ib.2)
  left_inv := by
    rintro ⟨⟨g,b,i⟩,j⟩
    simp
  right_inv := by
    rintro ⟨⟨j,g⟩,b⟩
    simp

theorem copies_doubled [Fintype G] [Fintype J] [Fintype K]
    (p : G → Piece) (hp : Cover m S p) (v : J → Point)
    (hd : Pairwise fun i j => Disjoint (shifted (v i) S) (shifted (v j) S))
    (e : G → Bool → K × Bool ≃ J)
    (he : ∀ g b i, v (e g b (i,true)) =
      v (e g b (i,false)) + s • vec ((p g).ax b)) :
    Doubled m s (⋃ j, shifted (v j) S) := by
  refine ⟨_,inferInstance,_,copies_cover p hp v hd,_,inferInstance,pairIndex e,?_⟩
  rintro ⟨g,b,i⟩
  refine ⟨rfl,rfl,?_⟩
  cases b
  · change v (e g false (i,true)) + (p g).c =
      v (e g false (i,false)) + (p g).c + s • vec ((p g).ax false)
    rw [he]
    abel
  · change v (e g true (i,false)) + (p g).c =
      v (e g true (i,true)) + (p g).c + s • (-vec ((p g).ax true))
    rw [he,smul_neg]
    abel

/-- The two opposite arms with their common centre form one straight
line of 2m+1 grid points. -/
def straightOrder (m : ℕ) : Spot m → Fin (2*m+1)
  | none => ⟨m,by omega⟩
  | some (false,i) => ⟨m + (i.val + 1), by omega⟩
  | some (true,i) => ⟨m - (i.val + 1), by omega⟩

theorem straightOrder_bijective (m : ℕ) : Function.Bijective (straightOrder m) := by
  constructor
  · rintro (_ | ⟨(_|_),i⟩) (_ | ⟨(_|_),j⟩) h <;>
      simp only [straightOrder,Fin.mk.injEq] at h <;>
      first | omega | rfl | congr; omega
  · intro j
    rcases lt_trichotomy j.val m with h | h | h
    · exact ⟨some (true,⟨m-j.val-1,by omega⟩), Fin.ext (by simp only [straightOrder]; omega)⟩
    · exact ⟨none,Fin.ext h.symm⟩
    · exact ⟨some (false,⟨j.val-m-1,by omega⟩), Fin.ext (by simp only [straightOrder]; omega)⟩

def straight (m : ℕ) (u : Point) (a : Fin 3) (j : ℕ) : Piece :=
  ⟨u + (m + (2*m+1)*j) • vec a, fun _ => a⟩

theorem straight_loc (u : Point) (a : Fin 3) (j : ℕ) (r : Spot m) :
    (straight m u a j).loc r = u + ((straightOrder m r).val + (2*m+1)*j) • vec a := by
  rcases r with _ | ⟨(_|_),i⟩
  · rfl
  · simp only [Piece.loc,straight,straightOrder,Piece.d,dir,Bool.false_eq_true,ite_false,
      add_smul]
    abel
  · simp only [Piece.loc,straight,straightOrder,Piece.d,dir,ite_true,smul_neg]
    have hx : m + (2*m+1)*j = m - (i.val+1) + (2*m+1)*j + (i.val+1) := by omega
    rw [hx,add_smul _ (i.val+1)]
    abel

/-- Package consecutive straight pieces into arbitrary parallel rows.
The hypotheses describe an exact grid parametrization, including the
choice of the direction of increasing row coordinate. -/
theorem grid_cover {L : ℕ} {R : Type} [Fintype R] (hd : 2*m+1 ∣ L)
    (a : Fin 3) (u : R → Point)
    (he : (Set.range (fun x : R × Fin L => u x.1 + x.2.val • vec a)) = S)
    (hi : Function.Injective (fun x : R × Fin L => u x.1 + x.2.val • vec a)) :
    ∃ (G : Type) (_ : Fintype G) (p : G → Piece),
      Cover m S p ∧ ∀ g b, (p g).ax b = a := by
  obtain ⟨k,hk⟩ := hd
  let e : Fin k × Spot m ≃ Fin L :=
    ((Equiv.refl (Fin k)).prodCongr
      (Equiv.ofBijective _ (straightOrder_bijective m))).trans
      (finProdFinEquiv.trans (finCongr (by rw [hk,mul_comm])))
  let p := fun x : R × Fin k => straight m (u x.1) a x.2.val
  have hloc (x : R) (j : Fin k) (r : Spot m) :
      (p (x,j)).loc r = u x + (e (j,r)).val • vec a := by
    rw [show (e (j,r)).val = (straightOrder m r).val + (2*m+1)*j.val from
      finProdFinEquiv_apply_val (j,straightOrder m r)]
    exact straight_loc ..
  refine ⟨R × Fin k,inferInstance,p,?_,fun _ _ => rfl⟩
  constructor
  · rintro ⟨x,j⟩ r
    rw [← he,hloc]
    exact ⟨(x,e (j,r)),rfl⟩
  · intro z hz
    rw [← he] at hz
    obtain ⟨⟨x,t⟩,rfl⟩ := hz
    obtain ⟨⟨j,r⟩,rfl⟩ := e.surjective t
    exact ⟨(x,j),r,hloc ..⟩
  · rintro ⟨x,j⟩ ⟨y,k⟩ r t h
    rw [hloc,hloc] at h
    have hxy := hi (a₁ := (x,e (j,r))) (a₂ := (y,e (k,t))) h
    have heq := e.injective (congrArg Prod.snd hxy)
    have hx : x = y := congrArg Prod.fst hxy
    have hj : j = k := congrArg Prod.fst heq
    exact ⟨Prod.ext hx hj,congrArg Prod.snd heq⟩

end Poly.TriBoard.Double
