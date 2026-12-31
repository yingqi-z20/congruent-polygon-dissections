module

public import Poly.SignedFlow
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! The exceptional lines have zero area, even after closing the
exceptional set under all translations in the cyclotomic lattice
and the cyclic group. The convex test patches are Borel sets. -/

noncomputable section
namespace Poly.Signed
open Set Complex Hepta Winding MeasureTheory
open scoped Classical

variable {P : ℂ → Prop}

theorem Off.ae (h : Off P) : ∀ᵐ z ∂volume, P z := by
  obtain ⟨L,hL,h⟩ := h
  let _ := hL.fintype
  have hn (l : L) : ∀ᵐ z ∂volume, det l.val.d (z-l.val.p) ≠ 0 := by
    let S := {z | det l.val.d (z-l.val.p) = 0}
    have hc : Convex ℝ S := by
      intro x hx y hy a b _ _ he
      change det l.val.d (x-l.val.p) = 0 at hx
      change det l.val.d (y-l.val.p) = 0 at hy
      change det l.val.d _ = 0
      simp only [det,sub_im,sub_re,add_im,add_re,smul_im,smul_re,smul_eq_mul] at hx hy ⊢
      linear_combination a * hx + b * hy +
        (l.val.d.re*l.val.p.im-l.val.d.im*l.val.p.re) * he
    have hd : Dense Sᶜ := (Off.line l.val.p l.val.ne).dense
    have hi := hd.interior_compl
    rw [compl_compl] at hi
    apply ae_iff.mpr
    apply measure_mono_null _ (hc.addHaar_frontier volume)
    exact fun _ hz => ⟨subset_closure (not_not.mp hz),by rw [hi]; simp⟩
  exact (ae_all_iff.mpr hn).mono (fun z hz => h z (fun l hl => hz ⟨l,hl⟩))

theorem Off.pre_mul (h : Off P) {a : ℂ} (ha : a ≠ 0) : Off (fun z => P (a*z)) := by
  obtain ⟨L,hL,h⟩ := h
  let sl (l : Line) : Line := ⟨a⁻¹*l.p,a⁻¹*l.d,mul_ne_zero (inv_ne_zero ha) l.ne⟩
  refine ⟨sl '' L,hL.image _,fun z hz => h (a*z) ?_⟩
  intro l hl he
  apply hz (sl l) (mem_image_of_mem sl hl)
  have hd := det_mul a⁻¹ l.d (a*z-l.p)
  rwa [mul_sub,inv_mul_cancel_left₀ ha,he,mul_zero] at hd

theorem Off.full_orbit (h : Off P) (n : ℕ) (s : ℂ) :
    ∀ᵐ z ∂volume, ∀ r : Fin n, ∀ d ∈ lattice n s, P (Flow.rot r*z+d) := by
  have ht (r : Fin n) (w : Uniform.Word) :
      ∀ᵐ z ∂volume, P (Flow.rot r*z+Uniform.value n s w) := by
    simpa only [sub_neg_eq_add] using
      ((Flow.off_shift h (-Uniform.value n s w)).pre_mul (Flow.rot_ne r)).ae
  exact (ae_all_iff.mpr (fun r => ae_all_iff.mpr (ht r))).mono fun z hz r d hd => by
    obtain ⟨w,rfl⟩ := Uniform.word_exists hd
    exact hz r w

namespace Flow

variable {K : Set ℂ} {A B n p q : ℕ}

theorem Tests.measurable (h : Tests A K) : MeasurableSet K := by
  obtain ⟨F,_,he⟩ := h
  have hK : K = ⋃ C : cells F K, {z | code F z = C.val} := by
    ext z
    constructor
    · exact fun hz => mem_iUnion.mpr ⟨⟨_,mem_cells.mpr ⟨z,hz,rfl⟩⟩,rfl⟩
    · intro hz
      obtain ⟨C,hz⟩ := mem_iUnion.mp hz
      obtain ⟨x,hx,ex⟩ := mem_cells.mp C.property
      exact Eq.mp (he _ _ (ex.trans (Eq.symm hz))) hx
  rw [hK]
  apply MeasurableSet.iUnion
  intro C
  obtain ⟨x,_,ex⟩ := mem_cells.mp C.property
  have he' : {z | code F z = C.val} =
      ⋂ t : F, {z | 0 ≤ eval t.val z ↔ 0 ≤ eval t.val x} := by
    ext z
    simp only [mem_ofPred_eq,← ex,code_eq_iff,mem_iInter]
    exact ⟨fun h t => h _ t.property,fun h t ht => h ⟨t,ht⟩⟩
  rw [he']
  apply MeasurableSet.iInter
  intro t
  have ht : Continuous (eval t.val) := by unfold eval det; fun_prop
  have hm := measurableSet_le (measurable_const (a := (0:ℝ))) ht.measurable
  by_cases hx : 0 ≤ eval t.val x
  · simpa only [hx,iff_true] using hm
  · simp only [hx,iff_false]
    exact hm.compl

theorem Fine.integrable {G : Graph n p q} {f : Current n} (h : Fine G A B f) (i : Fin n) :
    Integrable (fun z => (f i z : ℝ)) volume := by
  obtain ⟨ι,t,K,c,_,hk,he⟩ := h.direction i
  simp only [he,Int.cast_sum,Int.cast_mul]
  apply integrable_finsetSum
  intro j _
  apply Integrable.const_mul
  have hs : (fun z => (chi (K j) z : ℝ)) = (K j).indicator (fun _ => (1:ℝ)) := by
    funext z
    simp [chi,Set.indicator]
  rw [hs,integrable_indicator_iff (Tests.measurable (hk j).1.2)]
  exact integrableOn_const ((measure_mono (hk j).2.1).trans_lt
    (isCompact_closedBall (0:ℂ) 1).measure_lt_top).ne

theorem Solution.orbit_balance [NeZero p] [NeZero q] {G : Graph n p q} {f : Current n}
    (h : Solution G B f) :
    ∀ᵐ z ∂volume, ∀ r : Fin n, ∀ d ∈ lattice n G.s, ∀ c,
      G.div f c (rot r*z+d) = G.demand c (rot r*z+d) := h.balance.full_orbit n G.s

end Flow

end Poly.Signed
