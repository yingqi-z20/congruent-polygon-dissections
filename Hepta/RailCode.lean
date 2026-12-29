module
public import Hepta.PetalLogic

@[expose] public section
namespace Hepta.Rail

/-- Two Boolean triples of equal weight, each of weight at most one. -/
structure Tile where
  l : ℕ
  m : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  w : ℕ

def tile : ℕ → Tile
  | 1 => ⟨1,0,0,1,0,0⟩
  | 2 => ⟨1,0,0,0,1,0⟩
  | 3 => ⟨1,0,0,0,0,1⟩
  | 4 => ⟨0,1,0,1,0,0⟩
  | 5 => ⟨0,1,0,0,1,0⟩
  | 6 => ⟨0,1,0,0,0,1⟩
  | 7 => ⟨0,0,1,1,0,0⟩
  | 8 => ⟨0,0,1,0,1,0⟩
  | 9 => ⟨0,0,1,0,0,1⟩
  | _ => ⟨0,0,0,0,0,0⟩

theorem row (t : Tile) (h : t.l+t.m+t.r=t.u+t.v+t.w) (hb : t.l+t.m+t.r≤1) :
    ∃ i : Fin 10, t=tile i.val := by
  rcases t with ⟨l,m,r,u,v,w⟩
  dsimp at h hb
  have aux (a b c : ℕ) (e : a+b+c=1) :
      (a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1) := by omega
  by_cases he : l+m+r=0
  · exact ⟨0,by simp [tile];omega⟩
  rcases aux l m r (by omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases aux u v w (by omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩

def digit (p q t u : ℕ) := p+2*q+4*t+8*u
def join (d : ℕ) (v : ℕ → ℕ) := v 0+16*v 1+if d=3 then 256*v 2 else 0

def prev (d : ℕ) (v : ℕ → Tile) (j : ℕ) :=
  digit (v j).l (v ((j+d-1)%d)).u (v j).m (v j).v

def post (d : ℕ) (v : ℕ → Tile) (j : ℕ) :=
  digit (v j).m (v j).v (v ((j+1)%d)).r (v j).w

def code (v : ℕ → Tile) := (v 1).m+2*(v 0).m

structure Table where
  labels : ℕ → ℕ
  next : ℕ → ℕ
  value : ℕ → ℕ

def Table.rank (t : Table) (x : ℕ) := t.labels x / 256
def Table.tag (t : Table) (x : ℕ) := t.labels x % 256

def advance (t : Table) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => t.next (advance t n x)

def valid (d : ℕ) (t : Table) (v : ℕ → Tile) :=
  let s := join d (prev d v)
  let u := join d (post d v)
  let r := join d (fun j => prev d v ((j+1)%d))
  let a := t.tag s
  let b := t.tag u
  t.rank s < t.rank u ∨
    (t.rank u=t.rank s ∧
      ((d=3 ∧ a<3 ∧ b=(a+1)%3 ∧ t.tag r=(a+2)%3) ∨
       (3≤a ∧ 3≤b ∧ b=t.next a ∧ advance t (3*d) a=a ∧
        t.value a=(v 1).m+1-(v 0).m)))

instance (d : ℕ) (t : Table) (v : ℕ → Tile) : Decidable (valid d t v) := by
  unfold valid
  infer_instance

def Sound (d : ℕ) (t : Table) := ∀ v : ℕ → Tile,
    (∀ i<d, ∃ k : Fin 10, v i=tile k.val) → valid d t v

end Hepta.Rail
