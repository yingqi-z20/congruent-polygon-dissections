module

public import Rounding.Balance
public import Rounding.LemmaE
public import Rounding.Matching

@[expose] public section
/-! Uniform integerization after smoothing the projected difference.
The tolerance in the averaging hypothesis is chosen before its support,
and the scale of the local rule is then chosen before the component. -/
noncomputable section
namespace Rounding
open Graph
open scoped Classical

variable {V E I X : Type} [Fintype I] {G : Graph V E} {d B C N : ℕ}
    {A : Atlas G d B} {side : V → Bool} {f w : E → ℝ} {ε : ℝ}

theorem Atlas.conserved_of_sum_eq (hb : G.Bipartite side)
    (hs : ∀ v, ∑ e ∈ A.star v, f e = ∑ e ∈ A.star v, w e) : A.Conserved (f-w) := by
  intro v
  let s : ℝ := if side v = true then 1 else -1
  have h : (∑ e ∈ A.star v, (f-w) e) * s = 0 := by
    rw [show (∑ e ∈ A.star v, (f-w) e) = 0 from by
      simp only [Pi.sub_apply,Finset.sum_sub_distrib,hs v,sub_self],zero_mul]
  rw [Finset.sum_mul] at h
  refine (Finset.sum_congr rfl ?_).trans h
  intro e he
  have hne : G.src e ≠ G.dst e := by
    intro h'
    have hh := (hb e).1
    rw [h',(hb e).2] at hh
    contradiction
  rcases (A.mem_star _ _).mp he with rfl|rfl
  · simp [s,(hb e).1,hne.symm]
  · simp [s,(hb e).2,hne]

def tolerance (d B n : ℕ) (ε : ℝ) :=
  (ε/2) / (liftCost d B (liftLen B) n + 1)

theorem tolerance_pos (d B n : ℕ) (hε : 0 < ε) : 0 < tolerance d B n ε := by
  unfold tolerance liftCost
  positivity

theorem tolerance_mul (d B n : ℕ) (hε : 0 < ε) :
    liftCost d B (liftLen B) n * tolerance d B n ε ≤ ε/2 := by
  let a := liftCost d B (liftLen B) n
  have ha : 0 < a + 1 := by unfold a liftCost; positivity
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (tolerance_pos d B n hε).le).trans_eq (mul_div_cancel₀ _ ha.ne')

def kernelRadius (S : Finset (Grid d)) :=
  S.sup fun t => Finset.univ.sup fun j => (t j).natAbs

theorem kernel_subset (S : Finset (Grid d)) : S ⊆ box 0 (kernelRadius S) := by
  intro t ht
  refine mem_box.mpr fun j => ?_
  have h : (t j).natAbs ≤ kernelRadius S :=
    (Finset.le_sup (f := fun j => (t j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun t : Grid d => Finset.univ.sup fun i => (t i).natAbs) ht)
  simpa only [Pi.zero_apply,sub_zero,Int.natCast_natAbs] using Int.ofNat_le.mpr h

theorem Atlas.circuit_after_average (c : V) (kind : E → I) (step : I → Grid d)
    (he : ∀ e, A.π c (G.dst e) = A.π c (G.src e) + step (kind e))
    (hε : 0 < ε) (hf : Bounded B f) (hw : Interior ε w) (hc : A.Conserved (f-w))
    (S : Finset (Grid d)) (a : Grid d → ℝ)
    (ha : ∀ t ∈ S, 0 ≤ a t) (hs : ∑ t ∈ S, a t = 1)
    (havg : ∀ x i, |∑ t ∈ S, a t * G.flux (A.π c) kind (f-w) (x+t) i| ≤
      tolerance d B (Fintype.card I) ε) :
    ∃ g, Interior (ε/2) g ∧ G.CircuitSum (loopLen B (kernelRadius S))
      (exchangeCharge B d (joinLen B (kernelRadius S)) (B+1)) (f-g) := by
  have hb (e : E) : |(f-w) e| ≤ (B:ℝ)+1 := by
    refine (abs_sub _ _).trans (add_le_add (hf e).2 ?_)
    rw [abs_of_nonneg (hε.le.trans (hw e).1)]
    exact (hw e).2.trans (sub_le_self _ hε.le)
  obtain ⟨u,hu,hc'⟩ := Graph.balance A c kind step he hc (by positivity) hb S a
    (kernel_subset S) ha hs (tolerance_pos _ _ _ hε).le havg
  refine ⟨w+u,?_,by rw [← sub_sub]; exact hc'⟩
  intro e
  have h := abs_le.mp ((hu e).trans (tolerance_mul d B (Fintype.card I) hε))
  rw [Pi.add_apply]
  constructor <;> linarith [hw e]

/-- After projecting at a single root, the same average test suffices
for all the components. No root appears in the output. -/
theorem balance_rule (I : Type) [Fintype I] (d B : ℕ) (ε : ℝ)
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hε : 0 < ε)
    (S : Finset (Grid d)) (a : Grid d → ℝ)
    (ha : ∀ t ∈ S, 0 ≤ a t) (hs : ∑ t ∈ S, a t = 1) :
    ∃ L : ℕ, ∃ p : ℕ → Size, B ≤ L ∧
      (∀ i < Cover.J B d, core B L + (p i).w ≤ outer B L) ∧
      ∀ {V E : Type} {G : Graph V E} (A : Atlas G d B) {C : ℕ} (t : Labels V E B C),
        A.Proper t L → ∀ (c : V) (kind : E → I) (step : I → Grid d),
        (∀ e, A.π c (G.dst e) = A.π c (G.src e) + step (kind e)) →
        ∀ f w : E → ℝ, Bounded B f → Interior ε w → A.Conserved (f-w) →
        (∀ x i, |∑ u ∈ S, a u * G.flux (A.π c) kind (f-w) (x+u) i| ≤
          tolerance d B (Fintype.card I) ε) →
        A.Rounded f (A.roundFlow t L p f) ∧
        A.fromTable t L p (lookup d B C L p) f = A.roundFlow t L p f := by
  let k := loopLen B (kernelRadius S)
  let M := exchangeCharge B d (joinLen B (kernelRadius S)) (B+1)
  obtain ⟨L,p,h⟩ := plan_exists hd hB M (half_pos hε)
    (le_max_right (B*k) (newRadius B d))
  refine ⟨L,p,h.large,h.fits,?_⟩
  intro V E G A C t ht c kind step he f w hf hw hc havg
  obtain ⟨g,hg,hz⟩ := Atlas.circuit_after_average c kind step he hε hf hw hc S a ha hs havg
  have hr := Atlas.roundFlow_correct h ht hf hg hz
  exact ⟨hr, Atlas.lookup_eq h ht hf hr⟩

end Rounding
