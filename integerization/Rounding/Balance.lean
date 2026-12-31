module

public import Rounding.Exchange
public import Rounding.Mixture
public import Rounding.Regroup

@[expose] public section

/-! Pull the average of the projected circulation back to the graph.
Only the loop budget depends on the averaging translations. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I : Type} {G : Graph V E} {d B N : ℕ}
    {M η : ℝ} {z : E → ℝ}

def liftLen (B : ℕ) := B*(B+1)
def joinLen (B N : ℕ) := B*(N+B+1)
def loopLen (B N : ℕ) :=
  let k := joinLen B N
  1+k+k+k

private theorem routes (A : Atlas G d B) (c : V) (r : Grid d → V)
    (hr : ∀ x, A.π c (r x) = x) (kind : E → I) (step : I → Grid d)
    (he : ∀ e, A.π c (G.dst e) = A.π c (G.src e) + step (kind e)) :
    ∃ T : Grid d → I → List (E × Bool),
      (∀ x i, (T x i).length ≤ liftLen B) ∧
      (∀ x i a, net (T x i) a ≠ 0 → x ∈ box (A.π c (G.src a)) (B*liftLen B)) ∧
      (∀ t e, G.Trip (r (A.π c (G.src e) - t)) (r (A.π c (G.dst e) - t))
        (G.transport (A.π c) kind T t e)) := by
  let δ (i : I) := if step i ∈ box 0 B then step i else 0
  have hδ (i : I) : δ i ∈ box 0 B := by
    unfold δ
    split
    · assumption
    · simp
  have hstep (e : E) : δ (kind e) = step (kind e) := by
    have h := A.span c e
    rw [he] at h
    exact ite_eq_left (by simpa only [mem_box,Pi.add_apply,Pi.zero_apply,sub_zero,
      add_sub_cancel_left] using h)
  have hpath (x : Grid d) (i : I) :
      ∃ p, G.Trip (r x) (r (x + δ i)) p ∧ p.length ≤ liftLen B := by
    apply Link.trip
    apply A.charts.link_of_box c _ _ B
    change A.π c _ ∈ box (A.π c _) B
    rw [hr,hr]
    simpa only [mem_box,Pi.add_apply,Pi.zero_apply,sub_zero,add_sub_cancel_left] using hδ i
  choose T hT hlen using hpath
  refine ⟨T,hlen,?_,?_⟩
  · intro x i a ha
    have hb := ((hT x i).near A (net_mem ha)).trans (hlen x i)
    rw [A.geom.symm] at hb
    have hu := A.geom.upper c (G.src a) (r x)
    rw [hr] at hu
    exact mem_box.mpr fun j => (mem_box.mp hu j).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_left B hb))
  · intro t e
    unfold transport
    rw [he,add_sub_right_comm,← hstep]
    exact hT _ _

theorem balance [Fintype I] (A : Atlas G d B) (c : V) (kind : E → I) (step : I → Grid d)
    (he : ∀ e, A.π c (G.dst e) = A.π c (G.src e) + step (kind e))
    (hz : A.Conserved z) (hm : 0 ≤ M) (hb : ∀ e, |z e| ≤ M)
    (S : Finset (Grid d)) (w : Grid d → ℝ) (hN : S ⊆ box 0 N)
    (hw : ∀ t ∈ S, 0 ≤ w t) (hs : ∑ t ∈ S, w t = 1) (hη : 0 ≤ η)
    (hflux : ∀ x i, |∑ t ∈ S, w t * G.flux (A.π c) kind z (x+t) i| ≤ η) :
    ∃ u : E → ℝ, (∀ a, |u a| ≤ liftCost d B (liftLen B) (Fintype.card I) * η) ∧
      G.CircuitSum (loopLen B N) (exchangeCharge B d (joinLen B N) M) (z-u) := by
  choose r hr using A.onto c
  obtain ⟨T,hlen,hloc,ht⟩ := routes A c r hr kind step he
  let U (t : Grid d) := moved z (G.transport (A.π c) kind T t)
  have hx (t : Grid d) (h : t ∈ S) :
      G.CircuitSum (loopLen B N) (exchangeCharge B d (joinLen B N) M) (z-U t) := by
    let P (v : V) := r (A.π c v - t)
    have hK (v : V) : ∃ p, G.Trip v (P v) p ∧ p.length ≤ joinLen B N := by
      apply Link.trip
      apply A.charts.link_of_box c _ _ (N+B)
      change A.π c (r _) ∈ box (A.π c v) _
      rw [hr]
      refine mem_box.mpr fun j => ?_
      have hn := mem_box.mp (hN h) j
      simp only [Pi.zero_apply,sub_zero] at hn
      rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]
      exact hn.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    choose K hk using hK
    apply exchange A hz hm hb P K (G.transport (A.π c) kind T t) hk
    intro e
    refine ⟨ht t e,(hlen _ _).trans ?_⟩
    exact Nat.mul_le_mul_left B (by omega)
  refine ⟨fun a => ∑ t ∈ S, w t * U t a,
    regroup A c kind T hlen hloc z S w hη hflux,?_⟩
  have h := CircuitSum.mixture S w hw hs (fun t => z - U t) hx
  convert h using 1
  funext a
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]

end Rounding.Graph
