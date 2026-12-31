module

public import Poly.SectorPrune
public import Poly.SectorExact

@[expose] public section

/-! Near the corner with second coordinate zero and first coordinate
below w, exactly one of the two states is used in each equation.
Reversing an observed edge therefore gives further constraints, by
reading from its preceding and following edges. -/
namespace Poly.Lift.Restrict.Check

def prefixPoints (w : ℕ) : List Counts :=
  if 1 < w then [(0,0),(1,0)] else [(0,0)]

def strip (w : ℕ) (p : Counts) (U V : State) : List (List Var) :=
  bits.flatMap fun a => bits.map fun f => inputs w true p a f U V

def forward (w : ℕ) (U V : State) : List (List Var) :=
  (prefixPoints w).flatMap fun p => strip w p U V

def faces (w : ℕ) (U V : State) : List (List Var) :=
  forward w U V ++ forward w V U ++ strip w (w,0) U V

def compatible (K : Kind) (U V : State) := feasible (faces K.w U V)

def uniform (K : Kind) := (states K).all fun U =>
  (states K).all fun V => (U.length == V.length) || !(compatible K U V)

private theorem prefix_prop (K : Kind) (p : Counts) (h : p ∈ prefixPoints K.w) :
    p ∈ probes K.w true ∧ p.1 < K.w := by
  cases K <;> simp [prefixPoints,Kind.w] at h <;>
    first | subst p; simp [probes,Kind.w]
          | rcases h with rfl|rfl <;> simp [probes,Kind.w]

variable {K : Kind} {D : Field} {p : Counts} {w : ℕ} {x : Var → Bool}

private theorem no_right (h : p.1 < w) (V : State) (a : Bool) :
    V.filterMap (source w true p a false true) = [] := by
  induction V with
  | nil => rfl
  | cons b V ih =>
    rw [List.filterMap_cons,ih]
    have hn : source w true p a false true b = none := by
      simp [source]
      omega
    rw [hn]

private theorem no_left (h : p.1 < w) (U : State) (a : Bool) :
    U.filterMap (source w true p a true false) = [] := by
  induction U with
  | nil => rfl
  | cons b U ih =>
    rw [List.filterMap_cons,ih]
    have hn : source w true p a true false b = none := by
      simp [source]
      omega
    rw [hn]

def FitCorner (D : Field) (x : Var → Bool) (w : ℕ) :=
  ∀ j : ℕ, ∀ p ∈ probes w true, ∀ a f : Bool,
    ((inputs w true p a f (D j) (D (j+1))).filter x).length = 1

theorem strip_ok (h : FitCorner D x K.w) (j : ℕ) (hp : p ∈ probes K.w true) :
    ∀ row ∈ strip K.w p (D j) (D (j+1)), (row.filter x).length = 1 := by
  intro row hr
  obtain ⟨a,_,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr
  exact h j p hp a f

theorem forward_ok (h : FitCorner D x K.w) (j : ℕ) :
    ∀ row ∈ forward K.w (D j) (D (j+1)), (row.filter x).length = 1 := by
  intro row hr
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  exact strip_ok h j (prefix_prop K p hp).1 row hr

theorem reverse_ok (h : FitCorner D x K.w) (hc : Periodic D) (j : ℕ) :
    ∀ row ∈ forward K.w (D (j+1)) (D j), (row.filter x).length = 1 := by
  intro row hr
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨hp,ht⟩ := prefix_prop K p hp
  obtain ⟨a,_,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr
  cases f
  · have hh := h (j+1) p hp a false
    rw [inputs,no_right ht] at hh ⊢
    exact hh
  · obtain ⟨n,hn,he⟩ := hc
    have hh := h (j+n-1) p hp a true
    rw [show j+n-1+1 = j+n by omega,he] at hh
    rw [inputs,no_left ht] at hh ⊢
    exact hh

theorem compatible_ok (hf : Fits K D) (hc : Periodic D) (j : ℕ) :
    compatible K (D j) (D (j+1)) = true := by
  obtain ⟨x,h⟩ := hf true
  apply feasible_ok (x := x)
  intro row hr
  rw [faces,List.mem_append,List.mem_append] at hr
  rcases hr with (hr|hr)|hr
  · exact forward_ok h j row hr
  · exact reverse_ok h hc j row hr
  · exact strip_ok h j (by simp [probes]) row hr

theorem uniform_ok (hv : uniform K = true) (hf : Fits K D) (hs : ∀ j, D j ∈ states K)
    (hc : Periodic D) (j : ℕ) : (D j).length = (D (j+1)).length := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hv _ (hs j)) _ (hs (j+1))
  simpa [compatible_ok hf hc j] using hh

end Poly.Lift.Restrict.Check
