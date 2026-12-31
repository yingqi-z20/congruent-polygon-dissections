module

public import Poly.TriBoard

@[expose] public section

/-! The finite alphabet of residues is presented using integer representatives.
`Flow` has only length-preserving rules. The interpretation in terms of actual
chess pieces is proved separately, including the mirror rule. -/

namespace Poly.TriWords

abbrev Word := List ℤ

def desc (j : ℤ) (m : ℕ) : Word := (List.range m).map (fun i : ℕ => j - (i:ℤ))

def run (j : ℤ) (m : ℕ) : Word := List.replicate m j

def mirror (w : Word) : Word := w.mapIdx (fun (i : ℕ) j => -j - (i : ℤ))

def residue (m : ℕ) (w : Word) : Word := w.map (fun j => j % ((2*m+1:ℕ) : ℤ))

inductive Flow (m : ℕ) : Word → Word → Prop
| refl (u) : Flow m u u
| trans {u v w} : Flow m u v → Flow m v w → Flow m u w
| append {u v w x} : Flow m u v → Flow m w x → Flow m (u ++ w) (v ++ x)
| congr {u v} : residue m u = residue m v → Flow m u v
| flip {u v} : Flow m u v → Flow m (mirror v) (mirror u)
| vert (j) : Flow m (run j (2*m+1)) (run (j+1) (2*m+1))
| slant (j) : Flow m (desc j (2*m+1)) (desc (j+1) (2*m+1))
| flat (j) : Flow m (run j (m+1)) ((j+↑m+1) :: run (j+1) m)
| back (j) : Flow m (run j m ++ [j+↑m+1]) (run (j+1) (m+1))
| diag (j) : Flow m (desc j (m+1)) (desc (j+1) m ++ [j+1])
| other (j) : Flow m (j :: desc (j+↑m-1) m) (desc (j+↑m+1) m ++ [j+1])

end Poly.TriWords
