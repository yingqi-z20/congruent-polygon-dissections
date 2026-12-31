module

public import Rounding.DistanceCut

@[expose] public section

/-! An edge leaving the reachable set has both endpoints in the core:
otherwise it would extend the walk at no cost. The degree bound converts
the number of exits into a lower bound on newly reached core vertices. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical
variable {V E : Type} (G : Graph V E) (q : Finset V) (s : Finset E) (h : E → ℝ) (x : V)

def reached (i : ℕ) : Set V := {y | ∃ p : List E,
  (G.orient h).Walk (s.filter (fun e => h e ≠ 0)) x y p ∧ G.count q p ≤ i}

def reachedCore (i : ℕ) : Finset V := q.filter (· ∈ G.reached q s h x i)

theorem reached_mono : Monotone (G.reachedCore q s h x) := by
  intro i j hij y hy
  obtain ⟨hq,p,hp,hc⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hq,p,hp,hc.trans hij⟩

theorem reached_start (hx : x ∈ q) : 0 < (G.reachedCore q s h x 0).card :=
  Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,[],.nil _,le_rfl⟩⟩

theorem exits_new (i : ℕ) {e : E} (he : e ∈ G.exits s h (G.reached q s h x i)) :
    (G.orient h).dst e ∈ G.reachedCore q s h x (i+1) \ G.reachedCore q s h x i := by
  obtain ⟨hes,hne,⟨p,hp,hc⟩,hn⟩ := Finset.mem_filter.mp he
  have path := hp.append (.cons (Finset.mem_filter.mpr ⟨hes,hne⟩) (.nil ((G.orient h).dst e)))
  have hi : G.inner q e := by
    by_contra hi
    exact hn ⟨_,path,by simpa only [count_append,count_cons,hi,↓reduceIte,count_nil,
      zero_add,add_zero] using hc⟩
  have hd := ((G.orient_inner h q e).mpr hi).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hd,_,path,?_⟩,
    fun hu => hn (Finset.mem_filter.mp hu).2⟩
  rw [count_append,count_cons,ite_eq_left hi,count_nil,add_zero]
  exact Nat.succ_le_succ hc

theorem exits_upper {B : ℕ}
    (hdeg : ∀ v : V, (s.filter (fun e => G.src e = v ∨ G.dst e = v)).card ≤ B) (i : ℕ) :
    (G.exits s h (G.reached q s h x i)).card ≤
      ((G.reachedCore q s h x (i+1)).card - (G.reachedCore q s h x i).card) * B := by
  let I := G.reachedCore q s h x (i+1) \ G.reachedCore q s h x i
  let A (v : V) := s.filter (fun e => G.src e = v ∨ G.dst e = v)
  have hsub : G.exits s h (G.reached q s h x i) ⊆ I.biUnion A := by
    intro e he
    refine Finset.mem_biUnion.mpr ⟨_,G.exits_new q s h x i he,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,?_⟩⟩
    by_cases hz : h e < 0
    · exact Or.inl (ite_eq_left hz).symm
    · exact Or.inr (ite_eq_right hz).symm
  have hn : I.card = (G.reachedCore q s h x (i+1)).card - (G.reachedCore q s h x i).card :=
    Finset.card_sdiff_of_subset (G.reached_mono q s h x (Nat.le_succ i))
  rw [← hn]
  calc
    _ ≤ (I.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ I, (A v).card := Finset.card_biUnion_le
    _ ≤ I.card * B := by
      simpa only [smul_eq_mul] using
        I.sum_le_card_nsmul (fun v => (A v).card) B (fun v _ => hdeg v)

end Rounding.Graph
