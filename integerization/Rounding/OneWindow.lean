module

public import Rounding.Separation
public import Rounding.Local
public import Rounding.Window
public import Rounding.Prepare
public import Rounding.Smooth
public import Rounding.Budget

@[expose] public section

/-! A certified update in one window. The real witnesses appear in the
proof, while the output is exactly the deterministic function from Rule. -/

noncomputable section
namespace Rounding
open Graph
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B L C R H n ℓ : ℕ} {p : Size}
  {M M' ε η a : ℝ} {A : Atlas G d B} {t : Labels V E B C}
  {f g : E → ℝ}

def bit (x : ℝ) : Prop := x = 0 ∨ x = 1

def Bounded (B : ℕ) (f : E → ℝ) : Prop :=
  ∀ e, (∃ k : ℤ, f e = k) ∧ |f e| ≤ (B:ℝ)

def Interior (ε : ℝ) (g : E → ℝ) : Prop := ∀ e, ε ≤ g e ∧ g e ≤ 1-ε

def charge (d B : ℕ) (p : Size) : ℝ :=
  shiftConst B d (2*B) * ((p.r : ℝ)+1)

theorem charge_nonneg (d B : ℕ) (p : Size) : 0 ≤ charge d B p :=
  mul_nonneg (shiftConst_nonneg _ _ (by positivity)) (by positivity)

theorem Good.sub (h : Good d B L R p M M' ε H n ℓ η a) :
    core B L + p.w ≤ outer B L := by
  have hl := h.large
  unfold Size.extent at hl
  omega

namespace Atlas

/-- What remains after a window update. Formulating the estimates on
the full enlarged window lets disjoint windows be superposed. -/
structure Updated (A : Atlas G d B) (L : ℕ) (p : Size) (ε : ℝ) (c : V)
    (f F : E → ℝ) : Prop where
  legal : G.Legal (A.edges c (core B L+p.w)) f
    (lower (A.edges c (core B L+B^2)) f) (upper (A.edges c (core B L+B^2)) f) F
  bounded : Bounded B F
  keep : ∀ e, bit (f e) → bit (F e)
  tight : ∀ e ∈ A.edges c (core B L), bit (F e)
  remainder : ∃ u : E → ℝ, (∀ e ∈ A.edges c (outer B L), |u e| ≤ ε) ∧
    G.Packed (A.edges c (outer B L)) (A.π c) (shiftRadius B d) (charge d B p) (F-f-u)

private theorem margins (e : E) (he : e ∈ A.edges c (core B L+p.w)) :
    A.π c (G.src e) ∈ box 0 (p.extent B L) ∧
      A.π c (G.dst e) ∈ box 0 (p.extent B L) := by
  rw [mem_edges,mem_box] at he
  simp only [mem_box, Size.extent]
  constructor
  · exact fun i => (he i).trans (by omega)
  · intro i
    exact (abs_sub_le _ (A.π c (G.src e) i) _).trans
      ((add_le_add (mem_box.mp (A.span c e) i) (he i)).trans (by omega))

theorem optimize_update (ht : A.Proper t L) (hL : B ≤ L) (hd : 2 ≤ d)
    (h : Good d B L R p M M' ε H n ℓ η a)
    (hf : Bounded B f) (hg : Interior ε g) (hloc : A.Local R M (f-g)) (c : V) :
    A.Updated L p ε c f (A.optimize t L p f c) := by
  let s := A.edges c (core B L+p.w)
  let tight := A.edges c (core B L+B^2)
  let q := A.verts c (core B L)
  let S := A.edges c (outer B L)
  let F := A.optimize t L p f c
  have hB := A.geom.pos
  have htight : tight ⊆ s := A.edges_mono _ (Nat.add_le_add_left
    ((Nat.le_add_right ..).trans h.width) _)
  have hwin : s.card ≤ windowCount d B L p.w := A.edges_card c _
  have hfr : (s.filter fun e => ¬G.inner q e).card ≤ fringeCount d B L p.w :=
    A.noninner_card c (core B L) p.w (by
      have hl : 1 ≤ L := hB.trans hL
      unfold core
      exact le_trans (by omega : B ≤ 2*B) (Nat.le_mul_of_pos_right _ hl))
  obtain ⟨S₀,z,hs,hpack,hz⟩ := hloc c s
  have herr : (s.card : ℝ) * (M / (2:ℝ)^n) ≤ η :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwin)
      (div_nonneg h.mass (by positivity))).trans h.error
  have hcut : ∀ e ∈ S₀, A.π c (G.src e) ∈ box 0 (core B L+B^2+(R+1)*(H*n+4)) → e ∈ s :=
    fun e _ he => A.edges_mono _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h.width _)
      ((A.mem_edges ..).mpr he)
  obtain ⟨y,g₀,hp⟩ := G.prepare (A.π c) S₀ s tight f g z h.slope h.mass h.margin h.slow
    htight hs (fun e he => (A.mem_edges ..).mp he) hcut hpack hz (fun e _ => hg e)
    (fun e _ => (hf e).1) hB (fun e _ => (hf e).2) herr h.tiny h.close
  have hmin : G.Minimizes s f (lower tight f) (upper tight f)
      (G.measure q (A.π c) p.r) (tests d (p.extent B L) p.r) F :=
    G.chooseFlow_minimizes _ _ _ _ _ _ _ (ht.edge_inj hL c h.sub) hp.feasible
  have hq : q.card < 2^n := lt_of_le_of_lt (A.verts_card c _) h.count
  have hu := hp.control hmin.legal q (K := expansionK d B L) (by unfold expansionK; positivity)
    hq (A.incident_card s) (A.expansion c _)
  have hs₁ : ∀ e ∈ s, A.π c (G.src e) ∈ box 0 (p.extent B L) :=
    fun e he => (margins (A := A) (c := c) (p := p) e he).1
  have hs₂ : ∀ e ∈ s, A.π c (G.dst e) ∈ box 0 (p.extent B L) :=
    fun e he => (margins (A := A) (c := c) (p := p) e he).2
  have hsmall := h.small_moment hp hu hmin (fun e _ => A.span c e)
    (A.src_card c s) hs₁ hwin hfr
  refine ⟨hmin.legal,?_,?_,?_,?_⟩
  · intro e
    by_cases he : e ∈ s
    · exact ⟨hu.integral e he,hu.bound e he⟩
    · change (∃ k : ℤ, F e = k) ∧ |F e| ≤ (B:ℝ)
      rw [hmin.legal.2.2.2 e he]
      exact hf e
  · intro e hb
    by_cases he : e ∈ s
    · apply hu.keep e he <;> rcases hb with h₀ | h₁ <;> simp [*]
    · change bit (F e)
      rw [hmin.legal.2.2.2 e he]
      exact hb
  · intro e he
    exact hu.tight e (A.edges_mono _ (Nat.le_add_right ..) he)
  · obtain ⟨rep,hrep⟩ := (A.onto c).hasRightInverse
    obtain ⟨u,hu₁,_,hu₂⟩ := G.smooth_change s S (A.π c) rep B (p.extent B L) p.r
      (F-f) hd hB h.radius (by positivity) (mul_nonneg (by norm_num) h.allowance) hu.shift
      hmin.legal.2.1 hs₁ hs₂ (A.src_card c s) (A.short c) hrep
      (fun e he => A.edges_mono c h.large ((A.mem_edges ..).mpr he)) (A.span c) hsmall
    refine ⟨u,fun e he => (hu₁ e he).trans h.small,hu₂.congr ?_⟩
    intro e _
    by_cases he : e ∈ s
    · exact congrArg (· - u e) (ite_eq_left he)
    · change (if e ∈ s then (F-f) e else 0) - u e = (F-f-u) e
      rw [ite_eq_right he,Pi.sub_apply,Pi.sub_apply,hmin.legal.2.2.2 e he,sub_self]

end Atlas
end Rounding
