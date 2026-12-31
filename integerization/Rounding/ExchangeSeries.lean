module

public import Rounding.ExchangeBasic
public import Rounding.Trip

@[expose] public section

/-! A test edge can be visited only by paths starting nearby. Work on
that finite set of sources for both the signed sum and the total charge. -/

noncomputable section
namespace Rounding.Graph.Exchange
open scoped Classical

variable {V E : Type} {d B k : ℕ} {G : Graph V E} {M : ℝ} {z : E → ℝ}

/-- The excursion attached to an edge e is based at its reference source. -/
def excursion (G : Graph V E) (K : V → List (E × Bool)) (T : E → List (E × Bool))
    (e : E) : List (E × Bool) :=
  (e, true) :: (K (G.dst e) ++ flipTrip (T e) ++ flipTrip (K (G.src e)))

theorem closed {P : V → V} {K : V → List (E × Bool)} {T : E → List (E × Bool)}
    (hK : ∀ v, G.Trip v (P v) (K v) ∧ (K v).length ≤ k)
    (hT : ∀ e, G.Trip (P (G.src e)) (P (G.dst e)) (T e) ∧ (T e).length ≤ k) (e : E) :
    G.Trip (G.src e) (G.src e) (excursion G K T e) ∧
      (excursion G K T e).length ≤ 1+k+k+k := by
  obtain ⟨hs, ls⟩ := hK (G.src e)
  obtain ⟨hd, ld⟩ := hK (G.dst e)
  obtain ⟨ht, lt⟩ := hT e
  refine ⟨.forward e ((hd.append ht.flip).append hs.flip), ?_⟩
  simp only [excursion, List.length_cons, List.length_append, length_flipTrip]
  omega

theorem visits (A : Atlas G d B) {e : E} {v : V} {p : List (E × Bool)}
    (h : G.Trip (G.src e) v p)
    (hl : p.length ≤ k) {a : E} (ha : a ∈ traceSet p) :
    e ∈ A.edges (G.src a) (B*k) := by
  apply include_source A
  rw [A.geom.symm]
  exact (h.near A ha).trans hl

theorem charge (A : Atlas G d B) (hm : 0 ≤ M) (hb : ∀ e, |z e| ≤ M)
    {q : E → List (E × Bool)}
    (hq : ∀ e, G.Trip (G.src e) (G.src e) (q e) ∧ (q e).length ≤ 1+k+k+k) (a : E) :
    ∃ m : ℝ, HasSum (fun e => |z e| * uses (q e) a) m ∧ m ≤ exchangeCharge B d k M := by
  let s := A.edges (G.src a) (B*(1+k+k+k))
  have hz (e : E) (he : e ∉ s) : |z e| * uses (q e) a = 0 := by
    have h0 : uses (q e) a = 0 := by
      by_contra hne
      exact he (visits A (hq e).1 (hq e).2 (uses_mem hne))
    rw [h0, Nat.cast_zero, mul_zero]
  refine ⟨_, hasSum_sum_of_ne_finset_zero hz, ?_⟩
  calc
    _ ≤ ∑ _e ∈ s, M * ((1+k+k+k : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun e _ => ?_
      have huse := (uses_le_length (q e) a).trans (hq e).2
      exact mul_le_mul (hb e) (Nat.cast_le.mpr huse) (by positivity) hm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.edges_card ..)) (by positivity)

/-- For a fixed test edge, all stars needed by the connector potential
lie in the same finite window as the excursions. -/
theorem connector {A : Atlas G d B} (hz : A.Conserved z)
    {P : V → V} {K : V → List (E × Bool)}
    (hK : ∀ v, G.Trip v (P v) (K v) ∧ (K v).length ≤ k) (a : E) :
    ∑ e ∈ A.edges (G.src a) (B*(1+k+k+k)),
      z e * (net (K (G.src e)) a - net (K (G.dst e)) a) = 0 := by
  let U := (A.verts (G.src a) (B*k)).filter fun v => A.ρ (G.src a) v ≤ k
  refine cancel hz U _ (fun v => net (K v) a) ?_ ?_
  · intro v hv
    have hd : A.ρ (G.src a) v ≤ k := by
      rw [A.geom.symm]
      exact ((hK v).1.near A (net_mem hv)).trans (hK v).2
    refine Finset.mem_filter.mpr ⟨(A.mem_verts ..).mpr ?_, hd⟩
    have hup := A.geom.upper (G.src a) (G.src a) v
    rw [A.geom.origin] at hup
    exact mem_box.mpr fun i =>
      (mem_box.mp hup i).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left B hd))
  · intro v hv e he
    have hd := (Finset.mem_filter.mp hv).2
    apply include_source A
    rcases (A.mem_star ..).mp he with rfl | rfl
    · omega
    · have hh : A.ρ (G.dst e) (G.src e) ≤ 1 := by rw [A.geom.symm]; exact A.hop e
      exact (A.geom.tri (G.src a) (G.dst e) (G.src e)).trans (by omega)

theorem signed {A : Atlas G d B} (hz : A.Conserved z)
    {P : V → V} {K : V → List (E × Bool)} {T : E → List (E × Bool)}
    (hK : ∀ v, G.Trip v (P v) (K v) ∧ (K v).length ≤ k)
    (hT : ∀ e, G.Trip (P (G.src e)) (P (G.dst e)) (T e) ∧ (T e).length ≤ k) (a : E) :
    HasSum (fun e => z e * net (excursion G K T e) a) ((z - moved z T) a) := by
  let s := A.edges (G.src a) (B*(1+k+k+k))
  have outside (e : E) (he : e ∉ s) : a ∉ traceSet (excursion G K T e) :=
    fun ha => he (visits A (closed hK hT e).1 (closed hK hT e).2 ha)
  have hq (e : E) (he : e ∉ s) : z e * net (excursion G K T e) a = 0 := by
    have h0 : net (excursion G K T e) a = 0 :=
      not_ne_iff.mp fun hne => outside e he (net_mem hne)
    rw [h0, mul_zero]
  have hm (e : E) (he : e ∉ s) : z e * net (T e) a = 0 := by
    have h0 : net (T e) a = 0 := by
      by_contra hne
      apply outside e he
      simp only [excursion, trace_cons, trace_append, trace_flipTrip,
        Finset.mem_insert, Finset.mem_union]
      exact .inr (.inl (.inr (net_mem hne)))
    rw [h0, mul_zero]
  have ha : a ∈ s := include_source A (by rw [A.geom.refl]; omega)
  have hsum : ∑ e ∈ s, z e * (if a = e then 1 else 0) = z a := by
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro e _ he
      simp [Ne.symm he]
  have heq : (∑ e ∈ s, z e * net (excursion G K T e) a) = (z - moved z T) a := by
    calc
      _ = ∑ e ∈ s, (z e * (if a = e then 1 else 0) - z e * net (T e) a -
          z e * (net (K (G.src e)) a - net (K (G.dst e)) a)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [excursion, net_forward, net_append, net_flipTrip]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, Pi.sub_apply, moved,
          tsum_eq_sum hm, connector hz hK, sub_zero]
  rw [← heq]
  exact hasSum_sum_of_ne_finset_zero hq

end Rounding.Graph.Exchange
