module

public import Rounding.EnergyPath
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A dual certificate for the cost of a circulation.

To close a segment, drop its initial and terminal uncharged excursions.
A uniform cost bound K for segments with at most ℓ charged edges implies
that the cost of every walk, less K/ℓ per charged edge, is bounded above
by K. Its supremum over walks starting at each vertex is a potential. -/

@[expose] public section

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {G : Graph V E}

variable {s : Finset E} {q : Finset V} {x y : V} {p : List E}
variable {c : E → ℝ} {D B P R : ℝ} {ℓ : ℕ}

theorem short_cost (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D) (hDℓ : D ≤ ℓ)
    (hc : ∀ e ∈ s, |c e| ≤ P) (hz : ∀ e ∈ s, ¬G.inner q e → c e = 0)
    (hpath : ∀ u ∈ q, ∀ v ∈ q, ∃ r : List E,
      G.Walk s u v r ∧ (G.count q r : ℝ) ≤ D)
    (hclosed : ∀ (u : V) (r : List E), G.Walk s u u r →
      toll c r ≤ B * (G.count q r : ℝ)^2)
    (hp : G.Walk s x y p) (hm : G.count q p ≤ ℓ) :
    toll c p ≤ B * (2 * (ℓ : ℝ))^2 + P * D := by
  have hz' (u : List E) (hu : u ⊆ p) (h : G.count q u = 0) : toll c u = 0 := by
    have he := toll_bound (p := u) (fun e h => hp.mem (hu h)) hc hz
    simpa [h] using he
  by_cases he : G.count q p = 0
  · rw [hz' p (by exact fun _ h => h) he]
    positivity
  have hpos := Nat.pos_of_ne_zero he
  obtain ⟨a,b,u,rfl,hb,hu,ha⟩ := hp.start_core hpos
  rw [count_append, ha, zero_add] at hm hpos
  obtain ⟨r,t,v,ht,hr,_,hv,hmr⟩ := hb.cut_core hpos le_rfl
  have hmt : G.count q t = 0 := by
    rw [ht, count_append] at hmr
    omega
  have hca := hz' a (by intro e h; simp [h]) ha
  have hct := hz' t (by intro e h; simp [ht,h]) hmt
  obtain ⟨d,hd,hmd⟩ := hpath v hv u hu
  have e := hclosed u (r ++ d) (hr.append hd)
  rw [toll_append, count_append, Nat.cast_add] at e
  have hd' := (toll_bound (p := d) (fun _ h => hd.mem h) hc hz).trans
    (mul_le_mul_of_nonneg_left hmd hP)
  have hl : (G.count q r : ℝ) + G.count q d ≤ 2 * (ℓ : ℝ) := by
    rw [hmr, two_mul]
    exact add_le_add (by exact_mod_cast hm) (hmd.trans hDℓ)
  have hupp := e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) hB)
  rw [toll_append, hca, ht, toll_append, hct]
  linarith [(abs_le.mp hd').1]


private theorem adjusted_bound (hℓ : 0 < ℓ) (hR : 0 ≤ R)
    (hshort : ∀ u v p, G.Walk s u v p → G.count q p ≤ ℓ → toll c p ≤ R * ℓ)
    (hp : G.Walk s x y p) :
    toll c p - R * (G.count q p : ℝ) ≤ R * ℓ := by
  induction hn : G.count q p using Nat.strong_induction_on generalizing x p with
  | ind n ih =>
    by_cases hm : G.count q p ≤ ℓ
    · exact (sub_le_self _ (by positivity)).trans (hshort _ _ _ hp hm)
    obtain ⟨a,b,z,rfl,ha,hb,_,he⟩ := hp.cut_core hℓ (le_of_not_ge hm)
    rw [count_append, he] at hn
    have h₁ := hshort x z a ha he.le
    have h₂ := ih (G.count q b) (by omega) hb rfl
    rw [toll_append, ← hn, Nat.cast_add]
    linarith

theorem cost_potential (hℓ : 0 < ℓ) (hR : 0 ≤ R)
    (hshort : ∀ u v p, G.Walk s u v p → G.count q p ≤ ℓ → toll c p ≤ R * ℓ) :
    ∃ φ : V → ℝ, ∀ e ∈ s, c e + (φ (G.dst e) - φ (G.src e)) ≤ R := by
  let S (u : V) : Set ℝ :=
    {t | ∃ v p, G.Walk s u v p ∧ t = toll c p - R * (G.count q p : ℝ)}
  have ne (u : V) : (S u).Nonempty := ⟨_,u,[],.nil _,rfl⟩
  have bd (u : V) : BddAbove (S u) := by
    refine ⟨R * ℓ, ?_⟩
    rintro _ ⟨v,p,hp,rfl⟩
    exact adjusted_bound hℓ hR hshort hp
  refine ⟨fun u => sSup (S u), ?_⟩
  intro e he
  have hh : sSup (S (G.dst e)) ≤ sSup (S (G.src e)) - c e + R := by
    apply csSup_le (ne _)
    rintro _ ⟨v,p,hp,rfl⟩
    have hh : toll c (e :: p) - R * (G.count q (e :: p) : ℝ) ≤ sSup (S (G.src e)) :=
      le_csSup (bd _) ⟨v,e::p,.cons he hp,rfl⟩
    rw [toll_cons, count_cons, Nat.cast_add] at hh
    split at hh <;> push_cast at hh <;> linarith
  linarith

end Rounding.Graph
