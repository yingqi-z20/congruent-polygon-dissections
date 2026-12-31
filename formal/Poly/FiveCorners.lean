module

public import Poly.FiveCornersCover

@[expose] public section

/-! The vertex-counting exclusion in decidability/五等分的顶点计数.md.
All four choices of the step and reflection flag are excluded for every
n ≥ 7 coprime to six. Only inclusion and coverage enter the proof. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex
open scoped ComplexConjugate
variable {n : ℕ} {d : ℤ} {t : ℝ} {u : ℂ}

private theorem impossible (hn : 7 ≤ n) (ho : Odd n) (h₃ : (n:ℤ)%3 ≠ 0)
    (ht : t ≠ 0) (hd : d = 1 ∨ d = 2)
    (hu : u ∈ crown n 1) (hne : u ≠ 1) (h : allowed n t d u) : False := by
  have hn' : 3 ≤ n := by omega
  have hs : ∃ p, (0 ≤ p ∧ p ≤ 1) ∧ 0 < t*sigma p := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨1,by omega,by simpa [sigma]⟩
    · exact ⟨0,by omega,by simpa [sigma]⟩
  obtain ⟨p,hp,ht'⟩ := hs
  obtain ⟨c,hc,he⟩ := rot_index hn' ho hu hne
  have ha : allowed n t d (rot n c) := by
    rcases he with rfl | rfl
    · exact h
    · exact h.conj
  have hL : d*(n:ℤ) = n ∨ d*(n:ℤ) = 2*n := by rcases hd with rfl|rfl <;> simp
  refine count n (d*n) c p (by omega) h₃ hL hp hc
    (fun x => node n p x ∈ core n t d) (fun x => node n p x ∈ central n t d)
    (fun _ _ hx hy => core_interval hn' ht' hd hx hy)
    (fun _ _ hx hy => central_interval hn' ht' hd hx hy)
    (fun x h => by rwa [node_cycle hn']) ?_
    (side_repeat hn' ho ht hd hc.2.2 ha) ?_
  · intro x hx
    rw [node_sub,node_add]
    exact ha _ (subset_convexHull ℝ _ (node_vertex hn' ho hx))
  · intro hdn x hx hx₀ hx₁ he
    have h₁ : d = 1 := by rcases hd with hd|hd <;> subst d <;> omega
    subst d
    rw [show 6*(n:ℤ)-2*(1*n) = 4*n by ring] at he
    exact center_repeat hn ho ht' ha x hx hx₀ hx₁ he

/-- The five specified sets cannot have union equal to the mother.
The prototype is arbitrary, and the sets may overlap. The multiplier
u is any nonidentity rotational symmetry of the mother. -/
theorem no_combined (hn : 7 ≤ n) (hcop : Nat.Coprime n 6)
    (ht : t ≠ 0) (hd : d = 1 ∨ d = 2) (e : Bool)
    (hu : u ∈ crown n 1) (hne : u ≠ 1) (B : Set ℂ) :
    combined t d e u B ≠ frame n 1 := by
  have ho := Nat.coprime_two_right.mp (hcop.coprime_dvd_right (by decide : 2 ∣ 6))
  have h₃ : (n:ℤ)%3 ≠ 0 := fun h =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) (by omega) (by decide) hcop
  exact fun h => impossible hn ho h₃ ht hd hu hne (permitted (crown_unit ho.pos norm_one hu) h)

/-- The same statement in the integer angle-index notation of the article. -/
theorem no_cover (hn : 7 ≤ n) (hcop : Nat.Coprime n 6)
    (ht : t ≠ 0) (hd : d = 1 ∨ d = 2) (e : Bool)
    {h : ℤ} (hh : ¬ (n:ℤ) ∣ h) (B : Set ℂ) :
    combined t d e (root n ^ h) B ≠ frame n 1 := by
  have hr := root_primitive (show 0 < n by omega)
  have hu : root n ^ h ∈ crown n 1 := by
    change (root n ^ h)^n = 1^n
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hr.pow_eq_one,one_zpow,one_pow]
  exact no_combined hn hcop ht hd e hu (mt (hr.zpow_eq_one_iff_dvd h).mp hh) B

end Poly.FiveCorners
