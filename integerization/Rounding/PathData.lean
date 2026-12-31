module

public import Rounding.PatternReadBasic
public import Rounding.PatternGeometry
public import Rounding.Trip

/-! Item 4 of Lemma D. Read the complete inverse image of a finite grid
set and all walks of bounded length from it. The record retains parallel
edges, repeated visits and directions. A walk of length zero records a
vertex even if it is isolated. -/

@[expose] public section
noncomputable section
namespace Rounding.Pattern
open scoped Classical

variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I]
    {d m n : ℕ} {P : Pattern Γ I S T} {z z' : ℂ} {D : Set ℂ}

def word (P : Pattern Γ I S T) {z : ℂ} (p : List (P.E z × Bool)) :
    List ((I × Γ) × Bool) := p.map fun a => (a.1.val,a.2)

/-- Agreement up to m+n suffices regardless of the number of repetitions.
For a reverse traversal the edge is stored at the *next* vertex. -/
theorem Agree.trip (h : P.Agree z z' (m+n)) {x y : P.V z} {p}
    (hx : x.val.2 ∈ P.steps m) (hp : (P.graph z).Trip x y p) (hl : p.length ≤ n)
    (x' : P.V z') (he : x'.val = x.val) :
    y.val.2 ∈ P.steps (m+n) ∧ (∀ a ∈ P.word p, a.1.2 ∈ P.steps (m+n)) ∧
    ∃ (y' : P.V z') (q : List (P.E z' × Bool)), y'.val = y.val ∧
      (P.graph z').Trip x' y' q ∧ P.word q = P.word p := by
  induction hp generalizing m n x' with
  | nil x =>
    exact ⟨P.steps_mono (Nat.le_add_right ..) hx,by simp [word],x',[],he,.nil _,rfl⟩
  | forward e hp ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      change e.val.2 ∈ P.steps m at hx
      have he₁ := P.steps_mono (show m ≤ m+(n+1) by omega) hx
      let e' : P.E z' := ⟨e.val,(h.legal _ he₁ _).mp e.property⟩
      have hx' : x' = (P.graph z').src e' := Subtype.ext he
      obtain ⟨hy,hw,y',q,hy',hq,hq'⟩ := ih
        (h.mono (show m+1+n ≤ m+(n+1) by omega)) (add_mem_steps hx e.val.1)
        (Nat.le_of_succ_le_succ hl) ((P.graph z').dst e') rfl
      rw [show m+1+n = m+(n+1) by omega] at hy hw
      refine ⟨hy,?_,y',(e',true)::q,hy',hx'.symm ▸ .forward e' hq,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ht
        · exact he₁
        · exact hw a ht
      · exact congrArg (List.cons (e.val,true)) hq'
  | reverse e hp ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      change e.val.2 + P.v e.val.1 ∈ P.steps m at hx
      have he₀ := sub_mem_steps hx e.val.1
      rw [add_sub_cancel_right] at he₀
      have he₁ := P.steps_mono (show m+1 ≤ m+(n+1) by omega) he₀
      let e' : P.E z' := ⟨e.val,(h.legal _ he₁ _).mp e.property⟩
      have hx' : x' = (P.graph z').dst e' := Subtype.ext he
      obtain ⟨hy,hw,y',q,hy',hq,hq'⟩ := ih
        (h.mono (show m+1+n ≤ m+(n+1) by omega)) he₀
        (Nat.le_of_succ_le_succ hl) ((P.graph z').src e') rfl
      rw [show m+1+n = m+(n+1) by omega] at hy hw
      refine ⟨hy,?_,y',(e',false)::q,hy',hx'.symm ▸ .reverse e' hq,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ht
        · exact he₁
        · exact hw a ht
      · exact congrArg (List.cons (e.val,false)) hq'


private theorem finiteWords {α : Type} {W : Set α} (h : W.Finite) (n : ℕ) :
    {p : List α | p.length ≤ n ∧ ∀ a ∈ p, a ∈ W}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton ([] : List α)).subset (fun p hp => by simpa using hp.1)
  | succ n ih =>
    refine ((Set.finite_singleton ([] : List α)).union
      ((h.prod ih).image (fun a => a.1 :: a.2))).subset ?_
    rintro (_|⟨a,p⟩) hq
    · exact .inl rfl
    · exact .inr ⟨(a,p),⟨hq.2 a List.mem_cons_self,
        Nat.le_of_succ_le_succ hq.1,fun b hb => hq.2 b (List.mem_cons_of_mem a hb)⟩,rfl⟩

namespace Symmetry.Geometry

variable {H : Type} [Group H] [Fintype S] [Fintype T]
    [MulAction H I] [MulAction H S] [MulAction H T] {sym : P.Symmetry H D}
    (X : sym.Geometry d) (u : S ⊕ T) (Q : Finset (Grid d))

/-- All walks from the full inverse image. Offsets are relative to the
base vertex (u,0). At an illegal base vertex the answer is empty. -/
def pathData (n : ℕ) (z : ℂ) :
    Set (((S ⊕ T) × Γ) × ((S ⊕ T) × Γ) × List ((I × Γ) × Bool)) :=
  {w | z ∈ P.layer u ∧ ∃ (x y : P.V z) (p : List (P.E z × Bool)),
    X.grid (axes sym z) u x.val.1 x.val.2 ∈ Q ∧ (P.graph z).Trip x y p ∧
    p.length ≤ n ∧ (x.val,y.val,P.word p) = w}

private def reach : ℕ :=
  X.minimum * (Q.sup (fun b => Finset.univ.sup fun j => (b j).natAbs) + 1)

private theorem in_reach (hz : z ∈ D) (hu : z ∈ P.layer u)
    (x : P.V z) (hx : X.grid (axes sym z) u x.val.1 x.val.2 ∈ Q) :
    x.val.2 ∈ P.steps (X.reach Q) := by
  let c : P.V z := ⟨(u,0),by simpa using hu⟩
  let r := Q.sup (fun b => Finset.univ.sup fun j => (b j).natAbs)
  have hr (b : Grid d) (hb : b ∈ Q) : b ∈ box 0 r := by
    apply mem_box.mpr
    intro j
    have hh : (b j).natAbs ≤ r :=
      (Finset.le_sup (f := fun j => (b j).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun i => (a i).natAbs) hb)
    rw [Pi.zero_apply,sub_zero,← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hh
  apply link_steps_of_zero (x := c) rfl
  apply (X.dist le_rfl hz c x _).mp
  apply (X.atlas le_rfl z hz).geom.lower c c x r
  rw [(X.atlas le_rfl z hz).geom.origin, X.chart_at]
  simpa [c] using hr _ hx

theorem pathData_finite (hz : z ∈ D) (n : ℕ) : (X.pathData u Q n z).Finite := by
  let U := P.steps (X.reach Q + n)
  have hv := (Set.finite_univ (α := S ⊕ T)).prod U.finite_toSet
  have hw := ((Set.finite_univ (α := I)).prod U.finite_toSet).prod (Set.finite_univ (α := Bool))
  refine (hv.prod (hv.prod (finiteWords hw n))).subset ?_
  rintro _ ⟨hu,x,y,p,hx,hp,hl,rfl⟩
  have hm := X.in_reach u Q hz hu x hx
  have h : P.Agree z z (X.reach Q + n) :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  obtain ⟨hy,ha,_⟩ := h.trip hm hp hl x rfl
  exact ⟨⟨Set.mem_univ _,P.steps_mono (Nat.le_add_right ..) hm⟩,
    ⟨Set.mem_univ _,hy⟩,by simpa [word] using hl,
    fun a h₁ => ⟨⟨Set.mem_univ _,ha a h₁⟩,Set.mem_univ _⟩⟩


private theorem transfer_data (hz : z ∈ D) (ha : axes sym z = axes sym z')
    (h : P.Agree z z' (X.reach Q + n)) :
    X.pathData u Q n z ⊆ X.pathData u Q n z' := by
  rintro _ ⟨hu,x,y,p,hx,hp,hl,rfl⟩
  have hu' : z' ∈ P.layer u := by
    simpa using (h.layer _ (P.zero_mem_steps _) u).mp (by simpa using hu)
  have hm := X.in_reach u Q hz hu x hx
  let x' : P.V z' := ⟨x.val,(h.layer _ (P.steps_mono (Nat.le_add_right ..) hm) _).mp x.property⟩
  obtain ⟨_,_,y',q,hy',hq,hw⟩ := h.trip hm hp hl x' rfl
  refine ⟨hu',x',y',q,by rwa [← ha],hq,?_,?_⟩
  · have hlen : q.length = p.length := by simpa [word] using congrArg List.length hw
    exact hlen.le.trans hl
  · rw [hy',hw]

variable [Fintype H]

/-- A single finite affine decision table determines the axes *and*
all the labelled walks. Thus it also determines their coordinates, every
vertex over Q (take the empty walk) and all incident edges (for n ≥ 1). -/
theorem pathData_piecewise (hlayer : ∀ a, Piecewise D (fun z => z ∈ P.layer a))
    (hlegal : ∀ i, Piecewise D (fun z => z ∈ P.legal i)) (n : ℕ) :
    Piecewise D (fun z => (axes sym z, X.pathData u Q n z)) := by
  obtain ⟨s,hs⟩ := P.read_tests X.add hlayer hlegal (fun _ _ => 0)
    (fun _ _ => (0 : Fin 1)) (fun _ _ => (0 : Fin 1)) (axes sym)
    (fun _ => ⟨∅,fun _ _ _ _ _ => rfl⟩) (fun _ => ⟨∅,fun _ _ _ _ _ => rfl⟩)
    (fun _ => ⟨∅,fun _ _ _ _ _ => rfl⟩) (axes_tests sym) (X.reach Q + n)
  refine ⟨s,?_⟩
  intro z hz z' hz' he
  have h := hs z hz z' hz' he
  have ha : axes sym z = axes sym z' := by simpa using h.axis _ (P.zero_mem_steps _)
  exact Prod.ext ha (Set.Subset.antisymm (X.transfer_data u Q hz ha h.agree)
    (X.transfer_data u Q hz' ha.symm h.agree.symm))

end Symmetry.Geometry
end Rounding.Pattern
