module

public import Poly.SignedArea
public import Poly.SignedParameters
public import Poly.SignedUniformBounds

@[expose] public section

/-! The signed sectors in `families/有符号分割.md`, §§1–2, and
`families/整数半径的扇区.md`. The translation orbit identity below
keeps the uniform quantifiers required for the later flow construction.
It gives no nonnegative flow or congruent dissection by itself. -/

noncomputable section
namespace Poly.Signed
open Hepta Complex Set

variable {m p q : ℕ} {s d : ℂ}

/-- The index set, spatial bound and step bound precede the choice of n.
Each coefficient may be chosen in {-1,0,1}, with repeated terms allowed.
Reach bounds all rotated translations as well. -/
def UniformAnnulus (m p q : ℕ) (s : ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (M : ℝ) (J : ℕ),
    ∀ n : ℕ, 3 ≤ n → m ∣ n →
      ∃ (j : ι → Jump (lattice n s)) (c : ι → ℤ),
        (∀ k, |c k| ≤ 1 ∧ Uniform.support (j k) ⊆ Metric.closedBall (0:ℂ) M ∧
          Uniform.Reach n s J (j k).t) ∧
        Off (fun z => (p:ℤ)*chi (frame n 1) z - (q:ℤ)*chi (annulus n p q) z =
          ∑ k, c k * (j k).term n z)

theorem uniform_annulus (hm : 0 < m) (he : Even m) (hq : 0 < q)
    (hc : (multiplier p q : ℂ) ∈ coeff m) (ha : small q ∈ lattice m s) :
    UniformAnnulus m p q s := by
  obtain ⟨I,t,u,c,hc',hu⟩ := Uniform.uniform_identity hm he hq hc ha
  choose J hJ using fun k => (u k).steps
  refine ⟨I,t,∑ k, (u k).bound,∑ k, J k,?_⟩
  intro n hn hd
  let i : Uniform.Order m := ⟨n,hn,hd⟩
  refine ⟨fun k => (u k).jump i,
    fun k => c k * Uniform.orient n (u k).a (u k).b (u k).c,?_,hu i⟩
  intro k
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,hc' k,one_mul]
    exact Uniform.orient_bound _ _ _ _
  · have hle : (u k).bound ≤ ∑ k, (u k).bound :=
      Finset.single_le_sum (fun l _ => (u l).bound_nonneg) (Finset.mem_univ k)
    exact ((u k).support_le i).trans (Metric.closedBall_subset_closedBall hle)
  · intro r
    obtain ⟨w,hw,hi,hv⟩ := hJ k i r
    have hle : J k ≤ ∑ k, J k :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (J l)) (Finset.mem_univ k)
    exact ⟨w,hw.trans hle,hi,hv⟩

/-- A fixed cyclotomic multiplier and a fixed step parameter suffice
for every admissible order divisible by the chosen even conductor m. -/
theorem lattice_uniform (hm : 0 < m) (he : Even m) (hq : 0 < q)
    (hc : (multiplier p q : ℂ) ∈ coeff m) (hd : d ∈ coeff m) (hd' : d ≠ 0) :
    UniformAnnulus m p q (2*(q:ℂ)*d)⁻¹ :=
  uniform_annulus hm he hq hc (small_mem hd hd' q)

/-- With m = 8q(p+q), no cyclotomic membership assumptions are needed. -/
theorem uniform_at (p : ℕ) (hq : 0 < q) {a b : ℤ} (hp : 0 < param a b) :
    UniformAnnulus (conductor p q) p q (stepSize q a b : ℂ) := by
  rw [stepSize,ofReal_inv,ofReal_mul,ofReal_mul,ofReal_natCast,ofReal_ofNat]
  exact lattice_uniform (conductor_pos p hq) (conductor_even p q) hq
    (multiplier_mem p hq) (param_mem_conductor p hq _ _) (ofReal_ne_zero.mpr hp.ne')

/-- Choose the scale in any prescribed positive interval. -/
theorem uniform_interval (p : ℕ) (hq : 0 < q) {l u : ℝ} (hl : 0 < l) (h : l < u) :
    ∃ a b : ℤ, 0 < param a b ∧ l < stepSize q a b ∧ stepSize q a b < u ∧
      UniformAnnulus (conductor p q) p q (stepSize q a b : ℂ) := by
  obtain ⟨a,b,ha,hl',hu'⟩ := step_dense hq hl h
  exact ⟨a,b,ha,hl',hu',uniform_at p hq ha⟩

/-- In particular, the scale may be chosen arbitrarily close to the
midpoint of the two radii, before choosing the order of the polygon. -/
theorem uniform_near (p : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < param a b ∧ 0 < stepSize q a b ∧
      |stepSize q a b - (1 + radiusRatio p q)/2| < ε ∧
      UniformAnnulus (conductor p q) p q (stepSize q a b : ℂ) := by
  let x := (1 + radiusRatio p q)/2
  have hx : 0 < x := by unfold x; linarith [radius_ge p q]
  have hl : 0 < max (x/2) (x-ε) := lt_of_lt_of_le (half_pos hx) (le_max_left _ _)
  have hu : max (x/2) (x-ε) < x+ε := max_lt (by linarith) (by linarith)
  obtain ⟨a,b,ha,h₁,h₂,h⟩ := uniform_interval p hq hl hu
  have h₃ := lt_of_le_of_lt (le_max_right _ _) h₁
  exact ⟨a,b,ha,hl.trans h₁,abs_sub_lt_iff.mpr ⟨by change stepSize q a b - x < ε; linarith,
    by change x - stepSize q a b < ε; linarith⟩,h⟩

end Poly.Signed
