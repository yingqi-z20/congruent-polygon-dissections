module

public import Rounding.Integerize
public import Rounding.MatchingLift

@[expose] public section

/-! On a graph oriented from sources to targets, every incidence at a
fixed vertex has the same sign. Equal divergence then gives equal star
sums, and a zero-one flow realizes the prescribed natural degrees. -/

noncomputable section
namespace Rounding.Atlas
open scoped Classical
variable {V E : Type} {G : Graph V E} {d B k : ℕ} {M ε : ℝ}
  {A : Atlas G d B} {f g w F : E → ℝ} {side : V → Bool}

theorem Conserved.sum_eq (hc : A.Conserved (f-w)) (hb : G.Bipartite side) (v : V) :
    ∑ e ∈ A.star v, f e = ∑ e ∈ A.star v, w e := by
  let sign : ℝ := if side v = true then 1 else -1
  have hs : sign ≠ 0 := by unfold sign; split <;> norm_num
  have he (e : E) (he : e ∈ A.star v) :
      ((if G.src e = v then (1:ℝ) else 0) - (if G.dst e = v then 1 else 0)) = sign := by
    have hne : G.src e ≠ G.dst e := by
      intro h
      have h' := (hb e).1
      rw [h,(hb e).2] at h'
      contradiction
    rcases (A.mem_star v e).mp he with rfl | rfl
    · simp [sign,(hb e).1,hne.symm]
    · simp [sign,(hb e).2,hne]
  have hz : (∑ e ∈ A.star v, (f-w) e) * sign = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) (hc v)
    intro e he'
    rw [he e he']
  have h := (mul_eq_zero.mp hz).resolve_right hs
  simpa only [Pi.sub_apply,Finset.sum_sub_distrib,sub_eq_zero] using h

theorem Rounded.star_card (hr : A.Rounded f F) (hb : G.Bipartite side) (v : V) :
    (((A.star v).filter fun e => F e = 1).card : ℝ) = ∑ e ∈ A.star v, f e := by
  rw [← hr.2.sum_eq hb v,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro e _
  rcases hr.1 e with h | h <;> simp [h]

theorem Rounded.demands (hr : A.Rounded f F) (hb : G.Bipartite side)
    (n : V → ℕ) (hf : ∀ v, ∑ e ∈ A.star v, f e = (n v:ℝ)) :
    ∀ v, ((A.star v).filter fun e => F e = 1).card = n v :=
  fun v => Nat.cast_injective (R := ℝ) ((hr.star_card hb v).trans (hf v))

theorem Rounded.perfect (hr : A.Rounded f F) (hb : G.Bipartite side)
    (hf : ∀ v, ∑ e ∈ A.star v, f e = 1) :
    ∀ v, ∃! e, e ∈ A.star v ∧ F e = 1 := by
  intro v
  have hn := hr.demands hb (fun _ => 1) (by simpa using hf) v
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hn
  have h (e' : E) : e' ∈ A.star v ∧ F e' = 1 ↔ e' = e := by
    have hm : e' ∈ ((A.star v).filter fun a => F a = 1) ↔ e' = e := by rw [he,Finset.mem_singleton]
    simpa only [Finset.mem_filter] using hm
  exact ⟨e,(h e).mpr rfl,fun e' => (h e').mp⟩

theorem Rounded.perfect_of_conserved (hr : A.Rounded f F) (hb : G.Bipartite side)
    (hc : A.Conserved (f-w)) (hw : ∀ v, ∑ e ∈ A.star v, w e = 1) :
    ∀ v, ∃! e, e ∈ A.star v ∧ F e = 1 :=
  hr.perfect hb fun v => (hc.sum_eq hb v).trans (hw v)

theorem perfect_iff (A : Atlas G d B) (m : E → Prop) :
    G.Perfect m ↔ ∀ v, ∃! e, e ∈ A.star v ∧ m e := by
  simp only [Graph.Perfect,Graph.Incident,A.mem_star]

theorem Rounded.support (hr : A.Rounded f F) (hb : G.Bipartite side)
    (hf : ∀ v, ∑ e ∈ A.star v, f e = 1) : G.Perfect (fun e => F e ≠ 0) := by
  have h (e : E) : F e ≠ 0 ↔ F e = 1 := by
    rcases hr.1 e with h'|h' <;> simp [h']
  apply (A.perfect_iff _).mpr
  simpa only [h] using hr.perfect hb hf

theorem exists_perfect (A : Atlas G d B) (hd : 2 ≤ d) (hε : 0 < ε)
    (hf : Bounded B f) (hg : Interior ε g) (hz : G.CircuitSum k M (f-g))
    (hb : G.Bipartite side) (hs : ∀ v, ∑ e ∈ A.star v, f e = 1) :
    ∃ F, A.Rounded f F ∧ G.Perfect (fun e => F e = 1) := by
  obtain ⟨F,hF⟩ := A.exists_rounded hd hε hf hg hz
  exact ⟨F,hF,(A.perfect_iff _).mpr (hF.perfect hb hs)⟩

theorem exists_perfect_of_conserved (A : Atlas G d B) (hd : 2 ≤ d) (hε : 0 < ε)
    (hf : Bounded B f) (hg : Interior ε g) (hz : G.CircuitSum k M (f-g))
    (hb : G.Bipartite side) (hc : A.Conserved (f-w))
    (hw : ∀ v, ∑ e ∈ A.star v, w e = 1) :
    ∃ F, A.Rounded f F ∧ G.Perfect (fun e => F e = 1) :=
  A.exists_perfect hd hε hf hg hz hb (fun v => (hc.sum_eq hb v).trans (hw v))

end Rounding.Atlas
