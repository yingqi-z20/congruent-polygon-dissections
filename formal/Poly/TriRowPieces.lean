module

public import Poly.TriRowCompose

@[expose] public section

/-! The six nontrivial primitive rules are actual pieces. It suffices
to place the two vertical bends and a straight post, then reflect them. -/

namespace Poly.TriWords.Row
open Set TriBoard

def flatRight (m : ℕ) (j : ℤ) : Profile := fun i => if i = 0 then j+m+1 else j+1

def backLeft (m : ℕ) (j : ℤ) : Profile := fun i => if i = m then j-m else j

theorem post_patch (m : ℕ) (j : ℤ) :
    Patch m (2*m+1) (fun _ => j) (fun _ => j+1) := by
  refine ⟨by intros; omega,?_⟩
  have e : cells (2*m+1) (fun _ => j) (fun _ => j+1) =
      (fun p => ((j,0) : Point) + p) '' Band.column (2*m+1) := by
    ext p
    simp only [cells,Band.mem_move,Band.column,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub]
    omega
  rw [e,Band.column_piece]
  exact (Tiled.piece m _).translate _

theorem flat_patch (m : ℕ) (j : ℤ) :
    Patch m (m+1) (fun _ => j) (flatRight m j) := by
  let p : Piece := ⟨(j,0),fun b => if b then 1 else 0⟩
  have e : cells (m+1) (fun _ => j) (flatRight m j) = range (p.loc (m := m)) := by
    ext ⟨x,y⟩
    simp only [cells,flatRight,mem_ofPred_eq,mem_range]
    constructor
    · rintro ⟨hy,hy',hl,hr⟩
      by_cases hy₀ : y = 0
      · by_cases hx : x = j
        · exact ⟨none,by simp [p,Piece.loc,hx,hy₀]⟩
        · refine ⟨some (false,⟨(x-j-1).toNat,by omega⟩),?_⟩
          simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff]
          omega
      · refine ⟨some (true,⟨(y-1).toNat,by omega⟩),?_⟩
        simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff]
        omega
    · rintro ⟨_ | ⟨_ | _,i⟩,h⟩ <;>
        simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff] at h <;> omega
  refine ⟨by intro i _; unfold flatRight; omega,?_⟩
  rw [e]
  exact .piece m _

theorem back_patch (m : ℕ) (j : ℤ) :
    Patch m (m+1) (backLeft m j) (fun _ => j+1) := by
  let p : Piece := ⟨(j,m),fun b => if b then 0 else 1⟩
  have e : cells (m+1) (backLeft m j) (fun _ => j+1) = range (p.loc (m := m)) := by
    ext ⟨x,y⟩
    simp only [cells,backLeft,mem_ofPred_eq,mem_range]
    constructor
    · rintro ⟨hy,hy',hl,hr⟩
      by_cases hym : y = m
      · by_cases hx : x = j
        · exact ⟨none,by simp [p,Piece.loc,hx,hym]⟩
        · refine ⟨some (true,⟨(j-x-1).toNat,by omega⟩),?_⟩
          simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff]
          omega
      · refine ⟨some (false,⟨(m-y-1).toNat,by omega⟩),?_⟩
        simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff]
        omega
    · rintro ⟨_ | ⟨_ | _,i⟩,h⟩ <;>
        simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff] at h <;> omega
  refine ⟨by intro i _; unfold backLeft; omega,?_⟩
  rw [e]
  exact .piece m _

end Poly.TriWords.Row
