module

public import Poly.TriRowPadding
public import Poly.TriBandGeo

@[expose] public section

/-! Joining row profiles, stacking independent moves, and reflecting an entire patch. -/

namespace Poly.TriWords.Row
open TriBoard Set

variable {m n l : ℕ} {a b c d : Profile} {u v w z : Word}

theorem Patch.shift (h : Patch m n a b) (x : ℤ) : Patch m n (bump x a) (bump x b) := by
  have e : cells n (bump x a) (bump x b) = (fun p => ((x,0) : Point)+p) '' cells n a b := by
    ext p
    simp only [Band.mem_move,cells,bump,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,sub_zero]
    omega
  refine ⟨fun i hi => add_le_add_left (h.le i hi) _,?_⟩
  rw [e]
  exact h.tiled.translate _

theorem Move.trans (h : Move m n a b) (g : Move m n b c) : Move m n a c := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,g⟩ := g
  refine ⟨j+i,(h.trans (g.shift (amount m i))).congr (fun _ _ => rfl) ?_⟩
  intro y _
  rw [bump,bump,bump,amount_add,add_assoc]

theorem Patch.stack (h : Patch m n a b) (g : Patch m l c d) (u v : Profile)
    (hl : ∀ i < n, u i = a i ∧ v i = b i)
    (hr : ∀ i, n ≤ i → u i = c (i-n) ∧ v i = d (i-n)) :
    Patch m (n+l) u v := by
  let F := fun p => ((0,n) : Point) + p
  have e : cells (n+l) u v = cells n a b ∪ F '' cells l c d := by
    ext p
    simp only [F,Band.mem_move,cells,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_union]
    rcases lt_or_ge p.2.toNat n with hi | hi
    · rw [(hl _ hi).1,(hl _ hi).2]
      omega
    · rw [(hr _ hi).1,(hr _ hi).2,show (p.2 - n).toNat = p.2.toNat - n by omega]
      omega
  constructor
  · intro i hi
    rcases lt_or_ge i n with hi' | hi'
    · rw [(hl _ hi').1,(hl _ hi').2]
      exact h.le _ hi'
    · rw [(hr _ hi').1,(hr _ hi').2]
      exact g.le _ (by omega)
  · rw [e]
    refine h.tiled.union (g.tiled.translate _) (disjoint_left.mpr ?_)
    intro p
    simp only [F,Band.mem_move,cells,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub]
    omega

theorem Realizes.trans (h : Realizes m u v) (g : Realizes m v w) : Realizes m u w := by
  refine ⟨h.len.trans g.len,h.move.trans ?_⟩
  rw [h.len]
  exact g.move

theorem Realizes.append (h : Realizes m u v) (g : Realizes m w z) :
    Realizes m (u ++ w) (v ++ z) := by
  refine ⟨by simp only [List.length_append,h.len,g.len],?_⟩
  obtain ⟨i,hi⟩ := h.move
  obtain ⟨j,hj⟩ := g.move
  have hj' := hj.extend i
  rw [add_comm j i] at hj'
  rw [List.length_append]
  refine ⟨i+j,(hi.extend j).stack hj' _ _ ?_ ?_⟩
  · intro y hy
    exact ⟨entry_left hy,by rw [bump,bump,entry_left (h.len ▸ hy : y < v.length)]⟩
  · intro y hy
    exact ⟨entry_right hy,by rw [bump,bump,entry_right (h.len ▸ hy : v.length ≤ y),h.len]⟩

theorem Realizes.congr (h : residue m u = residue m v) : Realizes m u v := by
  have hl : u.length = v.length := by simpa [residue] using congrArg List.length h
  refine ⟨hl,Move.of_dvd ?_⟩
  intro i hi
  apply Int.modEq_iff_dvd.mp
  change entry u i % _ = entry v i % _
  rw [← entry_residue hi,← entry_residue (hl ▸ hi : i < v.length),h]

/-- Reflection in the oblique lattice, followed by a horizontal translation.
The subtraction of 1 accounts for the excluded right endpoint. -/
def reflect (x : ℤ) (p : Point) : Point := (x - p.1 - p.2 - 1,p.2)

def rev (x : ℤ) (u : Profile) : Profile := fun i => x - u i - i

theorem reflect_twice (x : ℤ) : Function.Involutive (reflect x) := by
  intro p
  ext <;> simp [reflect]; omega

theorem Patch.reflect (h : Patch m n a b) (x : ℤ) : Patch m n (rev x b) (rev x a) := by
  have he : cells n (rev x b) (rev x a) = Row.reflect x '' cells n a b := by
    ext p
    have eq : p ∈ Row.reflect x '' cells n a b ↔ Row.reflect x p ∈ cells n a b := by
      rw [← (reflect_twice x p), (reflect_twice x).injective.mem_set_image,reflect_twice x]
    rw [eq]
    simp only [cells,mem_ofPred_eq,Row.reflect,rev]
    omega
  constructor
  · intro i hi
    have := h.le _ hi
    unfold rev
    omega
  · rw [he]
    let flipB : Bool ≃ Bool := ⟨(!·),(!·),by intro b; cases b <;> rfl,by intro b; cases b <;> rfl⟩
    refine h.tiled.affine _ (reflect_twice x).injective flipB (fun _ => ![0,2,1]) ?_
    intro p b d j
    cases b <;> fin_cases d <;>
      simp [flipB,Row.reflect,dir,vec,Prod.ext_iff] <;> omega

theorem Move.flip (h : Move m n a b) : Move m n (rev 0 b) (rev 0 a) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,(h.reflect (amount m k)).congr ?_ ?_⟩
  all_goals intro i _; simp only [rev,bump]; omega

theorem Realizes.flip (h : Realizes m u v) : Realizes m (mirror v) (mirror u) := by
  have len (w : Word) : (mirror w).length = w.length := List.length_mapIdx
  refine ⟨by rw [len,len,h.len],?_⟩
  rw [len,← h.len]
  apply h.move.flip.congr
  · intro i hi
    rw [rev,entry_mirror (h.len ▸ hi : i < v.length),zero_sub]
  · intro i hi
    rw [rev,entry_mirror hi,zero_sub]

end Poly.TriWords.Row
