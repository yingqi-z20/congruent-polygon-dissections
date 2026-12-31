module

public import Poly.SignedFlowBound

@[expose] public section

/-! Sections 3 and 4 of families/有符号分割.md. Given the folding
paths and torus steps of families/环面流.md §1, the signed annulus
identity gives a legal equivariant integer current. A short-walk
existence hypothesis suffices even for the polynomial complexity.
Signs are unrestricted and this result is not a matching theorem. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex

namespace Flow
variable {n p q A B j k R : ℕ} [NeZero p] [NeZero q]
variable {G : Graph n p q} {f : Current n} {M : ℝ}

/-- Exact rotation law, pointwise legality, and simultaneous divergence
at all layers off a finite family of lines. -/
structure Solution (G : Graph n p q) (B : ℕ) (f : Current n) : Prop where
  patches : Fine G B B f
  legal : ∀ i z, ¬ G.legal i z → f i z = 0
  invariant : ∀ r i z, f (r+i) (rot r*z) = f i z
  balance : Off (fun z => ∀ c, G.div f c z = G.demand c z)

theorem Solution.mono (h : Solution G A f) (hb : A ≤ B) : Solution G B f :=
  { h with patches := h.patches.mono hb hb }

theorem Solution.abs_le (h : Solution G A f) (i : Fin n) (z : ℂ) : |f i z| ≤ A :=
  h.patches.abs_le i z

theorem Solution.divergence (h : Solution G A f) :
    Off (fun z =>
      (∀ c : Fin p, z ∈ frame n 1 → G.div f (.inl c) z = 1) ∧
      (∀ c : Fin q, z ∈ annulus n p q → G.div f (.inr c) z = -1)) := by
  apply h.balance.mono
  intro z hz
  constructor <;> intro c hc <;> simp [hz,Graph.demand,Graph.sign,Graph.area,chi,hc]

theorem Graph.Folding.solve [NeZero n] (H : G.Folding M k R) (hM : radiusRatio p q ≤ M)
    {Γ : AddSubgroup ℂ} {ι : Type} [Fintype ι]
    (u : ι → Jump Γ) (c : ι → ℤ)
    (hc : ∀ i, |c i| ≤ 1 ∧ Uniform.support (u i) ⊆ Metric.closedBall (0:ℂ) M ∧
      Uniform.Reach n G.s j (u i).t)
    (he : Off (fun z => imbalance n p q z = ∑ i, c i * (u i).term n z)) :
    ∃ f, Solution G (work n p q (Fintype.card ι) j k R) f := by
  obtain ⟨a,ha,eh⟩ := H.jumps u c hc he
  obtain ⟨b,hb,hdiv⟩ := (H.connectors hM j).add ha
  have hf := hb.sweep
  refine ⟨sweep b,hf.mono (Nat.le_add_right ..) (Nat.le_add_left ..),hf.legal,
    sweep_invariant b,?_⟩
  rw [G.sweep_div,hdiv]
  exact G.balance k eh

end Flow

open Flow

/-- The working radius is chosen first. For fixed folding displacement
and path length bounds k and R, a single polynomial exponent works at
every admissible order having those paths. -/
def UniformCurrents (m p q : ℕ) [NeZero p] [NeZero q] (s : ℂ) : Prop :=
  ∃ M : ℝ, radiusRatio p q ≤ M ∧ ∀ k R : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, ∀ [NeZero n] (G : Graph n p q), G.s = s → m ∣ n →
      G.Folding M k R → ∃ f, Solution G (n^B) f

variable {m p q : ℕ} [NeZero p] [NeZero q] {s : ℂ}

theorem UniformAnnulus.integer_flow (h : UniformAnnulus m p q s) : UniformCurrents m p q s := by
  obtain ⟨ι,t,M,j,h⟩ := h
  refine ⟨max M (radiusRatio p q),le_max_right _ _,fun k R => ?_⟩
  obtain ⟨B,hB⟩ := work_bound p q (Fintype.card ι) j k R
  refine ⟨B,fun n _ G hs hd H => ?_⟩
  obtain ⟨u,c,hc,he⟩ := h n G.hn hd
  have hc' : ∀ i, |c i| ≤ 1 ∧
      Uniform.support (u i) ⊆ Metric.closedBall (0:ℂ) (max M (radiusRatio p q)) ∧
      Uniform.Reach n G.s j (u i).t := fun i =>
    ⟨(hc i).1,(hc i).2.1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)),
      by rw [hs]; exact (hc i).2.2⟩
  have he' : Off (fun z => imbalance n p q z = ∑ i, c i * (u i).term n z) := by
    simp only [imbalance,Pi.sub_apply,Pi.smul_apply]
    simpa only [nsmul_eq_mul] using he
  obtain ⟨f,hf⟩ := H.solve (le_max_right _ _) u c hc' he'
  exact ⟨f,hf.mono (hB n G.hn)⟩

/-- No signed identities need be supplied by the caller. For any
positive p and q, choose the scale in a prescribed neighborhood of
the arithmetic mean of the radii. -/
theorem uniform_flow_near (p q : ℕ) [NeZero p] [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < param a b ∧ 0 < stepSize q a b ∧
      |stepSize q a b - (1 + radiusRatio p q)/2| < ε ∧
      UniformCurrents (conductor p q) p q (stepSize q a b : ℂ) := by
  obtain ⟨a,b,ha,hb,he,h⟩ := uniform_near p (NeZero.pos q) hε
  exact ⟨a,b,ha,hb,he,h.integer_flow⟩

end Poly.Signed
