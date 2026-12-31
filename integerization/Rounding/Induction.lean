module

public import Rounding.Batch
public import Rounding.Circuit

@[expose] public section
/-! A single choice of parameters, made before inspecting any component,
any temporary labels or any flow values. No auxiliary flow enters run. -/
noncomputable section
namespace Rounding
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B C L k R i : ℕ} {M ε α : ℝ}
  {A : Atlas G d B} {t : Labels V E B C} {p : ℕ → Size} {f g F : E → ℝ}

/-- Pointwise integrality with the prescribed capacities and divergence. -/
def Atlas.Rounded (A : Atlas G d B) (f F : E → ℝ) : Prop :=
  (∀ e, bit (F e)) ∧ A.Conserved (F-f)

structure Plan (d B R : ℕ) (M ε : ℝ) (L : ℕ) (p : ℕ → Size) : Prop where
  dim : 2 ≤ d
  large : B ≤ L
  room : newRadius B d ≤ R
  steps : ∃ (α : ℝ) (m : ℕ → ℝ), 0 < α ∧
    (Cover.J B d : ℝ) * α ≤ ε ∧ M ≤ m 0 ∧
    ∀ i < Cover.J B d, FeasibleSize d B L R (p i) (m i) (m (i+1)) α

theorem Plan.fits (h : Plan d B R M ε L p) (i : ℕ) (hi : i < Cover.J B d) :
    core B L + (p i).w ≤ outer B L := by
  obtain ⟨α,m,_,_,_,hs⟩ := h.steps
  obtain ⟨_,_,_,_,_,step⟩ := hs i hi
  exact step.sub

namespace Atlas

private def roomLeft (d B i : ℕ) (α : ℝ) := ((Cover.J B d - i : ℕ) : ℝ) * α

private theorem room_step (hi : i < Cover.J B d) (α : ℝ) :
    roomLeft d B i α = roomLeft d B (i+1) α + α := by
  unfold roomLeft
  rw [show Cover.J B d - i = Cover.J B d - (i+1) + 1 by omega]
  push_cast
  ring

/-- After i batches all edges covered by an earlier core are good. -/
private structure After (A : Atlas G d B) (t : Labels V E B C) (L R i : ℕ) (m α : ℝ)
    (f F : E → ℝ) : Prop where
  bounded : Bounded B F
  conserves : A.Conserved (F-f)
  done : ∀ j < i, ∀ c, A.active t L j c → ∀ e ∈ A.edges c (core B L), bit (F e)
  witness : ∃ g', Interior (roomLeft d B i α) g' ∧ A.Local R m (F-g')

private theorem run_after (plan : Plan d B R M ε L p) (ht : A.Proper t L)
    (hf : Bounded B f) (hg : Interior ε g) (hloc : A.Local R M (f-g))
    {m : ℕ → ℝ} (ha : 0 < α) (hε : (Cover.J B d : ℝ)*α ≤ ε) (hm : M ≤ m 0)
    (hsteps : ∀ i < Cover.J B d, FeasibleSize d B L R (p i) (m i) (m (i+1)) α)
    (hi : i ≤ Cover.J B d) :
    A.After t L R i (m i) α f (A.run t L p f i) := by
  induction i with
  | zero =>
    rw [run]
    refine ⟨hf,by rw [sub_self]; exact A.conserved_zero,fun _ hj => by omega,
      g,?_,hloc.mono le_rfl hm⟩
    intro e
    obtain ⟨h₁,h₂⟩ := hg e
    simp only [roomLeft,Nat.sub_zero]
    constructor <;> linarith
  | succ i ih =>
    obtain ⟨hb,hc,hgood,w,hw,hl⟩ := ih (Nat.le_of_succ_le hi)
    rw [room_step hi] at hw
    have hr : 0 ≤ roomLeft d B (i+1) α := mul_nonneg (Nat.cast_nonneg _) ha.le
    obtain ⟨step,hw'⟩ := batch_step ht plan.large plan.dim plan.room (hsteps i hi) hb hr hw hl i
    rw [run]
    refine ⟨step.bounded,?_,?_,hw'⟩
    · simpa only [sub_add_sub_cancel] using step.conserves.add hc
    · intro j hj c hact e he
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hji
      · exact step.tight _ hact _ he
      · exact step.keep _ (hgood j hji c hact e he)

theorem run_correct (plan : Plan d B R M ε L p) (ht : A.Proper t L)
    (hf : Bounded B f) (hg : Interior ε g) (hloc : A.Local R M (f-g)) :
    A.Rounded f (A.roundFlow t L p f) := by
  obtain ⟨α,m,ha,hε,hm,hstep⟩ := plan.steps
  have result := run_after plan ht hf hg hloc ha hε hm hstep le_rfl
  refine ⟨fun e => ?_,result.conserves⟩
  obtain ⟨c,j,hj,hsrc,_⟩ := (Cover.valid A.geom plan.large ht.paint).core _ _ (A.hop e)
  exact result.done j.val j.isLt c ⟨j,rfl,hj⟩ e ((A.mem_edges ..).mpr hsrc)

/-- The literal closed-walk hypothesis, with arbitrary multiplicities
and either traversal direction, supplies all needed local certificates. -/
theorem roundFlow_correct
    (plan : Plan d B (max (B*k) (newRadius B d)) M ε L p) (ht : A.Proper t L)
    (hf : Bounded B f) (hg : Interior ε g) (hz : G.CircuitSum k M (f-g)) :
    A.Rounded f (A.roundFlow t L p f) :=
  run_correct plan ht hf hg ((hz.localize A).mono (le_max_left _ _) le_rfl)

end Atlas
end Rounding
