module

public import Rounding
public import Poly.Euclidean
public import Poly.Scaling
public import Poly.WindingConvex
public import Poly.TriGrid
public import Poly.Tiling

/-! Small general facts used by every instance: piecewise tests, polygon
constructors, cyclotomic membership, pattern-graph edges, and the bridge
from `Rounding.Tiling.Dissects` to `Poly.Admits`. -/

@[expose] public section
noncomputable section

open Rounding Set
open scoped Classical

namespace Existence
variable {α : Type*} {D : Set ℂ}

theorem pw_const (c : α) : Piecewise D (fun _ => c) := ⟨∅, fun _ _ _ _ _ => rfl⟩

theorem pw_pos (l : ℂ →ᵃ[ℝ] ℝ) : Piecewise D (fun x => 0 < l x) :=
  ⟨{l}, fun _ _ _ _ h => propext (h l (Finset.mem_singleton_self l))⟩

theorem pw_nonneg (l : ℂ →ᵃ[ℝ] ℝ) : Piecewise D (fun x => 0 ≤ l x) := by
  refine ⟨{-l}, fun x _ y _ h => ?_⟩
  have h' := h (-l) (Finset.mem_singleton_self _)
  simp only [FunLike.coe_neg, Pi.neg_apply, Left.neg_pos_iff] at h'
  exact propext (show 0 ≤ l x ↔ 0 ≤ l y by rw [← not_lt, ← not_lt, h'])

theorem pw_add {f g : ℂ → ℝ} (hf : Piecewise D f) (hg : Piecewise D g) :
    Piecewise D (fun x => f x + g x) := hf.map₂ hg (· + ·)

theorem pw_ite {p : ℂ → Prop} {f g : ℂ → α} (hp : Piecewise D p) (hf : Piecewise D f)
    (hg : Piecewise D g) : Piecewise D (fun x => if p x then f x else g x) :=
  hp.map₂ (hf.map₂ hg Prod.mk) (fun b q => if b then q.1 else q.2)

theorem pw_and {p q : ℂ → Prop} (hp : Piecewise D p) (hq : Piecewise D q) :
    Piecewise D (fun x => p x ∧ q x) := hp.map₂ hq And

theorem pw_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} (h : ∀ i ∈ s, Piecewise D (f i)) :
    Piecewise D (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using pw_const (D := D) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact pw_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pw_pi {J : Type*} [Finite J] {X : Type*} {g : J → ℂ → X}
    (h : ∀ j, Piecewise D (g j)) : Piecewise D (fun z j => g j z) := by
  let _ := Fintype.ofFinite J
  choose s hs using h
  refine ⟨Finset.univ.biUnion s, fun x hx y hy he => funext fun j => ?_⟩
  exact hs j x hx y hy fun l hl => he l (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hl⟩)

theorem pw_hull {V : Set ℂ} (hv : V.Finite) : Piecewise D (fun x => x ∈ convexHull ℝ V) :=
  (Piecewise.convexHull hv).mono (subset_univ _)

-- Polygons constructors
theorem polygons_hull {V : Set ℂ} (hv : V.Finite) (hi : (interior (convexHull ℝ V)).Nonempty) :
    Tiling.Polygons (convexHull ℝ V) :=
  ⟨{convexHull ℝ V}, finite_singleton _, by simpa using ⟨⟨V, hv, rfl⟩, hi⟩, (sUnion_singleton _).symm⟩

theorem polygons_union {A B : Set ℂ} (ha : Tiling.Polygons A) (hb : Tiling.Polygons B) :
    Tiling.Polygons (A ∪ B) := by
  obtain ⟨K, hK, hc, rfl⟩ := ha
  obtain ⟨L, hL, hd, rfl⟩ := hb
  exact ⟨K ∪ L, hK.union hL, fun C hC => hC.elim (hc C) (hd C), (sUnion_union K L).symm⟩

theorem polygons_image {A : Set ℂ} (h : Tiling.Polygons A) (g : ℂ ≃ᵢ ℂ) :
    Tiling.Polygons (g '' A) := by
  obtain ⟨K, hK, hc, rfl⟩ := h
  refine ⟨image g '' K, hK.image _, ?_, image_sUnion⟩
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨⟨V, hV, rfl⟩, hi⟩ := hc C hC
  exact ⟨⟨g '' V, hV.image _, Hepta.iso_hull g V⟩, by rw [← Hepta.iso_int]; exact hi.image _⟩

-- compat theorems (compat/Poly.lean is NOT in any lean_lib; must be re-proved)
theorem polygons_iff_region {Q : Set ℂ} : Tiling.Polygons Q ↔ Hepta.Region Q := by
  constructor
  · rintro ⟨K,hK,hc,he⟩
    exact ⟨K,hK,fun C h => ⟨(hc C h).1,(hc C h).2⟩,he⟩
  · rintro ⟨K,hK,hc,he⟩
    exact ⟨K,hK,fun C h => ⟨(hc C h).finite,(hc C h).thick⟩,he⟩

theorem dissects_iff_admits {n k : ℕ} (hn : 0 < n) :
    Tiling.Dissects (Hepta.frame n 1) k ↔ Poly.Admits n k := by
  refine Iff.trans ?_ (Poly.splits_iff_admits hn)
  constructor
  · rintro ⟨Q,e,hq,h⟩
    exact ⟨⟨Q,e,polygons_iff_region.mp h.polygons,hq,h.cover,h.disjoint⟩⟩
  · rintro ⟨D⟩
    exact ⟨D.P,D.f,D.thick,polygons_iff_region.mpr D.shape,D.cover,D.apart,fun _ => D.thick⟩

-- dilate of frame: real scale
theorem dilate_frame (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    Tiling.dilate a (Hepta.frame n 1) = Hepta.frame n (a : ℂ) := by
  rw [← Poly.scale_frame n (Complex.ofReal_ne_zero.mpr ha)]
  unfold Tiling.dilate
  simp only [Complex.real_smul]

-- cyclotomic membership
variable {n : ℕ} {s ζ : ℂ}
theorem mem_gen (s ζ : ℂ) (j : ℕ) : s * ζ ^ j ∈ cyclotomicGroup s ζ :=
  AddSubgroup.subset_closure ⟨j, rfl⟩

theorem mul_mem (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) {v : ℂ} (hv : v ∈ cyclotomicGroup s ζ) (k : ℕ) :
    ζ ^ k * v ∈ cyclotomicGroup s ζ := by
  rw [← Orbit.cyclotomic_rotate hn hζ s k]
  exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩

theorem conj_mem (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hs : (starRingEnd ℂ) s = s)
    {v : ℂ} (hv : v ∈ cyclotomicGroup s ζ) : (starRingEnd ℂ) v ∈ cyclotomicGroup s ζ := by
  have hu : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
  have hc : (starRingEnd ℂ) ζ = ζ ^ (n - 1) := by
    have h1 : ζ * (starRingEnd ℂ) ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    have h2 : ζ * ζ ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn, hζ.pow_eq_one]
    exact mul_left_cancel₀ (hζ.ne_zero hn.ne') (h1.trans h2.symm)
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [map_mul, map_pow, hs, hc, ← pow_mul]
    exact mem_gen s ζ _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx

-- Link edges in a pattern graph
variable {Γ : AddSubgroup ℂ} {I S T : Type}
theorem edge_fwd (P : Pattern Γ I S T) (z : ℂ) (i : I) (a : Γ) (h : z + (a : ℂ) ∈ P.legal i) :
    (P.graph z).Link ⟨(.inl (P.src i), a), (P.ends _ _ h).1⟩
      ⟨(.inr (P.dst i), a + P.v i), by rw [AddSubgroup.coe_add, ← add_assoc]; exact (P.ends _ _ h).2⟩ 1 :=
  Graph.Link.edge (G := P.graph z) ⟨(i, a), h⟩

theorem edge_bwd (P : Pattern Γ I S T) (z : ℂ) (i : I) (a : Γ) (h : z + (a : ℂ) ∈ P.legal i) :
    (P.graph z).Link
      ⟨(.inr (P.dst i), a + P.v i), by rw [AddSubgroup.coe_add, ← add_assoc]; exact (P.ends _ _ h).2⟩
      ⟨(.inl (P.src i), a), (P.ends _ _ h).1⟩ 1 :=
  Graph.Link.edge_rev (G := P.graph z) ⟨(i, a), h⟩

-- translation transport of links between base points (via Symmetry.iso with h = 1)
theorem link_shift {H : Type} [Group H] [MulAction H I] [MulAction H S] [MulAction H T]
    {P : Pattern Γ I S T} (sym : P.Symmetry H D) (z : ℂ) (hz : ∀ a : Γ, z + (a : ℂ) ∈ D)
    (h : H) (b : Γ) (x y : P.V z) (k : ℕ) :
    (P.graph z).Link x y k ↔
      (P.graph (sym.g h z + (b : ℂ))).Link ((sym.iso z hz h b).vertex x) ((sym.iso z hz h b).vertex y) k :=
  (sym.iso z hz h b).link_iff x y k


theorem hull_thick {V : Set ℂ} {a b c : ℂ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hp : 0 < Poly.Winding.det (b-a) (c-a)) : (interior (convexHull ℝ V)).Nonempty :=
  (Poly.Winding.tri_cell hp).thick.mono
    (interior_mono (convexHull_mono (by simp [Set.insert_subset_iff, ha, hb, hc])))

theorem polygons_tri {a b c : ℂ} (hp : 0 < Poly.Winding.det (b-a) (c-a)) :
    Tiling.Polygons (convexHull ℝ ({a,b,c} : Set ℂ)) :=
  polygons_iff_region.mpr (Poly.region_cell (Poly.Winding.tri_cell hp))

theorem polygons_frame {n : ℕ} (hn : 3 ≤ n) : Tiling.Polygons (Hepta.frame n 1) := by
  refine ⟨{Hepta.frame n 1}, finite_singleton _, ?_, (sUnion_singleton _).symm⟩
  rintro C rfl
  exact ⟨⟨_, Hepta.crown_finite (by omega), rfl⟩, Poly.TriGrid.frame_interior hn⟩


/-- conjugation closure when `conj s = s * ζ ^ m` (e.g. `m = 0` for real `s`,
`m = n/2` for purely imaginary `s` and even `n`). -/
theorem conj_mem' {n : ℕ} {s ζ : ℂ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (m : ℕ)
    (hs : (starRingEnd ℂ) s = s * ζ ^ m) {v : ℂ} (hv : v ∈ cyclotomicGroup s ζ) :
    (starRingEnd ℂ) v ∈ cyclotomicGroup s ζ := by
  have hu : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
  have hc : (starRingEnd ℂ) ζ = ζ ^ (n - 1) := by
    have h1 : ζ * (starRingEnd ℂ) ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    have h2 : ζ * ζ ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn, hζ.pow_eq_one]
    exact mul_left_cancel₀ (hζ.ne_zero hn.ne') (h1.trans h2.symm)
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [map_mul, map_pow, hs, hc, ← pow_mul, mul_assoc, ← pow_add]
    exact mem_gen s ζ _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx


variable {P : Pattern Γ I S T}

theorem boundedPaths_of_generators {Δ : Set Γ} (hΔ : AddSubgroup.closure Δ = ⊤) (n m : ℕ)
    (h : ∀ z ∈ D, ∃ s : Γ → P.V z, (∀ v : P.V z, (P.graph z).Link v (s v.val.2) n) ∧
        Generate.Steps (P.graph z) s Δ m) :
    P.BoundedPaths D := by
  intro T
  obtain ⟨k, hk⟩ := Generate.route_finite hΔ n m T
  refine ⟨k, fun z hz x y hxy => ?_⟩
  obtain ⟨s, hs, hst⟩ := h z hz
  exact hk (P.graph z) (fun v => v.val.2) s hs hst x y hxy

theorem card_two : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by
  rw [Fintype.card_fin, Complex.finrank_real_complex]

/-- PeriodCover from a ZSpan fundamental parallelogram contained in one layer. -/
theorem periodCover_of_parallelogram (a b : Γ) (hab : LinearIndependent ℝ ![(a:ℂ),(b:ℂ)])
    (u : S ⊕ T)
    (hf : ZSpan.fundamentalDomain (basisOfLinearIndependentOfCardEqFinrank hab card_two) ∩ D ⊆ P.layer u)
    (hd : ∀ z ∈ D, ∀ v : Γ, z + (v : ℂ) ∈ D) : P.PeriodCover D := by
  refine Pattern.PeriodCover.of_domain a b hab _ u hf ?_ hd
  intro z _
  let e := basisOfLinearIndependentOfCardEqFinrank hab card_two
  obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain e z
  have he : (⇑e : Fin 2 → ℂ) = ![(a:ℂ),(b:ℂ)] := coe_basisOfLinearIndependentOfCardEqFinrank hab card_two
  have hv' : (v : ℂ) + z ∈ ZSpan.fundamentalDomain e := hv
  have hmem : (v : ℂ) ∈ Submodule.span ℤ (Set.range e) := v.property
  generalize (v : ℂ) = w at hmem hv'
  rw [he] at hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  refine ⟨c 0, c 1, ?_⟩
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [hc, add_comm]
  exact hv'


theorem shift_zero' (U : Set ℂ) : Tiling.shift 0 U = U := by
  ext x; simp [Tiling.mem_shift]

end Existence
