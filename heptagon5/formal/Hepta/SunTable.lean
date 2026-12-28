module
public import Hepta.SunG0
public import Hepta.SunG1
public import Hepta.SunG2
public import Hepta.SunH0
public import Hepta.SunH1
public import Hepta.SunH2
public import Hepta.SunX0
public import Hepta.SunX1
public import Hepta.SunX2
public import Hepta.SunY0
public import Hepta.SunY1
public import Hepta.SunY2

@[expose] public section
namespace Hepta.Sun
open Gap Mix.Play


def wide : Target := ⟨[⟨14,0,0,-5,true⟩,⟨0,7,0,-4,true⟩,⟨0,0,7,1,true⟩,⟨0,0,-7,1,true⟩],[⟨⟨0,0⟩,true⟩]⟩
def six : Target := ⟨[⟨84,0,0,-13,true⟩,⟨-84,0,0,15,true⟩,⟨0,84,0,-55,true⟩,⟨0,-84,0,57,true⟩,⟨0,1,1,0,true⟩,⟨0,-7,-7,1,true⟩],[⟨⟨0,-1⟩,false⟩]⟩
def lineH : Target := ⟨[⟨2,2,0,-1,false⟩,⟨-2,-2,0,1,false⟩],[]⟩
def lineX : Target := ⟨[⟨4,-2,0,1,false⟩,⟨-4,2,0,-1,false⟩],[]⟩
def lineY : Target := ⟨[⟨2,-4,0,3,false⟩,⟨-2,4,0,-3,false⟩],[]⟩
def half : Target := ⟨[⟨-14,0,-14,3,true⟩,⟨-14,0,7,2,true⟩,⟨7,0,0,-1,false⟩,⟨-6,0,0,1,false⟩],[⟨⟨-1,0⟩,false⟩]⟩
def west : Target := ⟨[⟨-1,0,-1,0,true⟩,⟨14,0,14,3,true⟩,⟨7,0,0,-1,false⟩,⟨-7,0,0,2,false⟩],[⟨⟨-1,0⟩,false⟩]⟩
def east : Target := ⟨[⟨0,1,1,0,true⟩,⟨0,-14,-14,3,true⟩,⟨0,7,0,-5,false⟩,⟨0,-7,0,6,false⟩],[⟨⟨0,-1⟩,false⟩]⟩

def results : List Target := [wide,six,lineH,lineX,lineY]
def Checked (R : List Row) (T : List Target) :=
  ∀ i : ℕ, i<3 → Solved ⟨supply origin false i,R,T⟩

theorem tableG : Checked [] results := by
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact sunG0_solved
  · exact sunG1_solved
  exact sunG2_solved

theorem tableH : Checked lineH.rows [half] := by
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact sunH0_solved
  · exact sunH1_solved
  exact sunH2_solved

theorem tableX : Checked lineX.rows [west] := by
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact sunX0_solved
  · exact sunX1_solved
  exact sunX2_solved

theorem tableY : Checked lineY.rows [east] := by
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact sunY0_solved
  · exact sunY1_solved
  exact sunY2_solved

end Hepta.Sun

