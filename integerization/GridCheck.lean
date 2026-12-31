import Rounding.WholeMatching

/-! Nonvacuity and sign test. Two copies of the infinite square lattice.
Each left vertex sees the nine right vertices within sup distance one.
The integer input is -7 at the centre and 1 in every other direction. -/
noncomputable section
open Rounding Rounding.Graph
open scoped Classical

namespace GridCheck

abbrev L := Grid 2
abbrev V := L × Bool
abbrev E := {p : L × L // p.2 ∈ box p.1 1}

def G : Graph V E := ⟨fun e => (e.val.1,true),fun e => (e.val.2,false)⟩
def diag (x : L) : E := ⟨(x,x),by simp⟩
def rev (e : E) : E := ⟨e.val.swap,mem_box.mpr fun i => by
  rw [abs_sub_comm]
  exact mem_box.mp e.property i⟩

theorem rev_rev : Function.Involutive rev := fun _ => rfl

def row (x : L) : Finset E :=
  (box x 1).attach.map ⟨fun y => ⟨(x,y.val),y.property⟩,by
    intro y z h
    exact Subtype.ext (congrArg (fun e : E => e.val.2) h)⟩
def col (x : L) : Finset E := (row x).map ⟨rev,rev_rev.injective⟩

theorem mem_row (x : L) (e : E) : e ∈ row x ↔ e.val.1 = x := by
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp h
    rfl
  · rintro rfl
    exact Finset.mem_map.mpr ⟨⟨_,e.property⟩,Finset.mem_attach _ _,rfl⟩

theorem mem_col (x : L) (e : E) : e ∈ col x ↔ e.val.2 = x := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
    exact (mem_row _ _).mp hy
  · intro h
    exact Finset.mem_map.mpr ⟨rev e,(mem_row _ _).mpr h,rfl⟩

theorem card_row (x : L) : (row x).card = 9 := by simp [row]
theorem card_col (x : L) : (col x).card = 9 := by simp [col,card_row]

def star (x : V) : Finset E := if x.2 then row x.1 else col x.1

theorem mem_star (x : V) (e : E) : e ∈ star x ↔ G.src e = x ∨ G.dst e = x := by
  rcases x with ⟨x,_|_⟩ <;> simp [star,G,mem_row,mem_col]

theorem degree (x : V) : (star x).card = 9 := by
  unfold star
  split <;> simp [card_row,card_col]

theorem short (x y : V) (h : y.1 ∈ box x.1 1) : G.Link x y 9 := by
  have ha : G.Link (x.1,true) (y.1,false) 1 := Link.edge (G := G) ⟨(x.1,y.1),h⟩
  have hb : G.Link (x.1,false) (y.1,true) 1 :=
    (Link.edge (G := G) (rev ⟨(x.1,y.1),h⟩)).symm
  have hy : G.Link (y.1,true) (y.1,false) 1 := Link.edge (G := G) (diag y.1)
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩
  · exact (hb.trans hy).mono (by decide)
  · exact hb.mono (by decide)
  · exact ha.mono (by decide)
  · exact (ha.trans hy.symm).mono (by decide)

def chart : Chart G 2 9 where
  pos := by decide
  π := Prod.fst
  onto x := ⟨(x,true),rfl⟩
  span e := mem_box.mpr fun i => (mem_box.mp e.property i).trans (by decide)
  short := short
  fiber x := {(x,false),(x,true)}
  mem_fiber x y := by rcases y with ⟨y,_|_⟩ <;> simp
  fiber_card x := by simp
  star := star
  mem_star := mem_star
  degree x := (degree x).le

theorem bound : G.GridBound Prod.fst 9 where
  pos := by decide
  degree v := by
    rw [show {e | G.Incident v e} = (star v : Set E) from Set.ext fun e => (mem_star v e).symm,
      Set.encard_coe_eq_coe_finsetCard, degree]
  onto c z := by
    let v : V := (z,true)
    exact ⟨v,⟨_,(chart.charts.le_iff_link c v _).mp le_rfl⟩,rfl⟩
  fiber c z := by
    refine (Set.encard_le_encard (s := {x : V | Orbit.Connected G c x ∧ x.1 = z}) (t := (chart.fiber z : Set V))
      (fun x h => (chart.mem_fiber _ x).mpr h.2)).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact ENat.natCast_le_natCast.mpr (chart.fiber_card z)
  span := chart.span
  short _ _ _ := short _ _

def f (e : E) : ℤ := if e.val.1 = e.val.2 then -7 else 1
def g (_ : E) : ℝ := 1/9

/-- Starting at x on the left, go to y, back up at y, go to x,
and back up at x. For x = y this includes repeated traversals. -/
def square (e : E) : List (E × Bool) :=
  [(e,true),(diag e.val.2,false),(rev e,true),(diag e.val.1,false)]

theorem closed (e : E) : G.Circuit (square e) := by
  exact ⟨_,.forward e (.reverse (diag e.val.2) (.forward (rev e)
    (.reverse (diag e.val.1) (.nil _))))⟩

def hit (e j : E) : ℝ := if e = j then 1 else 0
def mid (e : E) : ℝ := if e.val.1 = e.val.2 then 9 else 0

theorem diag_sum (p : E → L) (s : L → Finset E)
    (hm : ∀ x e, e ∈ s x ↔ p e = x) (hc : ∀ x, (s x).card = 9) (e : E) :
    HasSum (fun j => hit e (diag (p j))) (mid e) := by
  have h (j : E) : hit e (diag (p j)) = if e.val.1 = e.val.2 ∧ p j = e.val.1 then 1 else 0 := by
    unfold hit
    have he : e = diag (p j) ↔ e.val.1 = e.val.2 ∧ p j = e.val.1 := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨ha,hb⟩
        apply Subtype.ext
        exact Prod.ext hb.symm (ha.symm.trans hb.symm)
    simp only [he]
  simp_rw [h]
  have hs : (∑ j ∈ s e.val.1, if e.val.1 = e.val.2 ∧ p j = e.val.1 then (1:ℝ) else 0) =
      mid e := by
    calc
      _ = ∑ _j ∈ s e.val.1, if e.val.1 = e.val.2 then (1:ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp only [and_iff_left ((hm ..).mp hj)]
      _ = mid e := by by_cases hx : e.val.1 = e.val.2 <;> simp [mid,hx,hc]
  rw [← hs]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp [← hm,hj]

theorem direct (e : E) : HasSum (fun j => hit e j) 1 :=
  hasSum_ite_eq' e (1:ℝ)

theorem flipped (e : E) : HasSum (fun j => hit e (rev j)) 1 := by
  have hv : ∀ j, e = rev j ↔ rev e = j := fun j =>
    ⟨fun h => by rw [h,rev_rev j], fun h => by rw [← h,rev_rev e]⟩
  simp only [hit,hv]
  exact hasSum_ite_eq' _ _

theorem net_square (e j : E) :
    net (square j) e =
      (hit e j + hit e (rev j)) - (hit e (diag j.val.1) + hit e (diag j.val.2)) := by
  simp only [square,net_forward,net_reverse,hit]
  simp only [net,List.count_nil,Nat.cast_zero]
  split_ifs <;> ring

theorem uses_step (e j : E) (b : Bool) (p : List (E × Bool)) :
    (uses ((j,b)::p) e:ℝ) = hit e j + uses p e := by
  cases b <;> by_cases h : e = j <;> simp [uses,hit,h,Ne.symm] <;> ring

theorem uses_square (e j : E) :
    (uses (square j) e:ℝ) =
      (hit e j + hit e (rev j)) + (hit e (diag j.val.1) + hit e (diag j.val.2)) := by
  simp only [square,uses_step]
  simp [uses]
  ring

theorem circuits : G.CircuitSum 4 9 ((fun e => (f e:ℝ))-g) := by
  have pos (e : E) := (direct e).add (flipped e)
  have neg (e : E) := (diag_sum (fun j => j.val.1) row mem_row card_row e).add
    (diag_sum (fun j => j.val.2) col mem_col card_col e)
  refine ⟨E,square,fun _ => 4/9,fun e => ⟨closed e,by simp [square]⟩,?_,?_⟩
  · intro e
    simp_rw [net_square]
    have he : ((fun j => (f j:ℝ))-g) e = 4/9 * ((1+1) - (mid e + mid e)) := by
      by_cases h : e.val.1 = e.val.2 <;> norm_num [f,g,mid,h]
    rw [he]
    exact ((pos e).sub (neg e)).mul_left _
  · intro e
    refine ⟨|4/9| * ((1+1) + (mid e + mid e)),?_,?_⟩
    · simp_rw [uses_square]
      exact ((pos e).add (neg e)).mul_left _
    · by_cases h : e.val.1 = e.val.2 <;> norm_num [mid,h]

theorem supported (e : E) : |f e| ≤ (9:ℤ) := by
  unfold f
  split <;> norm_num

theorem margin : Interior (1/9) g := by
  intro e
  norm_num [g]

theorem weight (v : V) : ∑ e ∈ bound.coordinates.star v, g e = 1 := by
  have he : bound.coordinates.star v = star v := Finset.ext fun e =>
    (bound.coordinates.mem_star _ _).trans (mem_star v e).symm
  rw [he]
  norm_num [g,degree]

/-- No input assumptions, on an actual infinite graph with nonzero divergence. -/
theorem matching : ∃ m, G.Perfect m :=
  bound.coordinates.exists_perfect (by decide) (by norm_num) supported margin circuits
    (side := Prod.snd) (fun _ => ⟨rfl,rfl⟩) weight

/-- The same test via the integer-only interface. -/
theorem binary_flow :
    ∃ F : E → ℤ, (∀ e, F e = 0 ∨ F e = 1) ∧ G.divergence F = G.divergence f :=
  bound.integerize (by decide) (by norm_num) supported margin circuits

#print axioms matching
#print axioms binary_flow

end GridCheck
