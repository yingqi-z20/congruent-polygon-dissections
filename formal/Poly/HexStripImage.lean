module

public import Poly.HexStripSquare

@[expose] public section

/-! The continuous lift and its actual two-coordinate projections.
Including degenerate images of tiles does not enlarge the square. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta

variable {n : ℕ} {ι : Type*}

namespace Paving

theorem Coord.continuousOn {T : Paving n ι} [Finite ι] {d : ℂ} (X : T.Coord d) :
    ContinuousOn X.F (frame n 1) := by
  rw [← T.cover]
  apply (locallyFinite_of_finite T.tile).continuousOn_iUnion (fun t => (T.cell t).body.closed)
  intro t
  let E := paraMap (T.p t) (T.hu t) (T.hv t)
  let f : ℂ → ℝ := fun z => X.F (T.p t) + (E.symm z).1 * delta d (T.u t) +
    (E.symm z).2 * delta d (T.v t)
  have hf : Continuous f := by
    exact (continuous_const.add (E.symm.continuous.fst.mul continuous_const)).add
      (E.symm.continuous.snd.mul continuous_const)
  apply hf.continuousOn.congr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  rw [X.local_value t a b ha hb]
  have he : T.p t + a • T.u t + b • T.v t = E (a,b) :=
    (paraMap_apply _ (T.hu t) (T.hv t) (a,b)).symm
  simp only [he,f,Homeomorph.symm_apply_apply]

variable (T : Paving (2*n) ι) [Fintype ι]

def project (hn : 3 ≤ n) (i j : Fin n) (z : ℂ) : ℝ × ℝ :=
  ((T.coord hn i).F z,(T.coord hn j).F z)

theorem project_continuous (hn : 3 ≤ n) (i j : Fin n) :
    ContinuousOn (T.project hn i j) (frame (2*n) 1) :=
  (T.coord hn i).continuousOn.prodMk (T.coord hn j).continuousOn

namespace Axes
variable {T} (A : T.Axes)

private theorem interval (hn : 3 ≤ n) (i : Fin n) (t : ι) :
    Icc (A.lo hn i t) (A.hi hn i t) =
      (fun a : ℝ => (T.coord hn i).F (T.p t) + a * A.amount i t) '' Icc 0 1 := by
  let x := (T.coord hn i).F (T.p t)
  change uIcc x (x + A.amount i t) = _
  rw [← segment_eq_uIcc,segment_eq_image',add_sub_cancel_left]
  rfl

private theorem project_eval (hn : 3 ≤ n) (t : ι) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    T.project hn (A.U t) (A.V t) (T.p t + a • T.u t + b • T.v t) =
      ((T.coord hn (A.U t)).F (T.p t) + a * A.amount (A.U t) t,
       (T.coord hn (A.V t)).F (T.p t) + b * A.amount (A.V t) t) := by
  simp only [project,Coord.local_value _ t a b ha hb,A.delta_u hn,A.delta_v hn,amount,
    A.distinct t,(A.distinct t).symm,↓reduceIte,mul_zero,add_zero]

theorem project_tile (hn : 3 ≤ n) {i j : Fin n} (t : A.Pair i j) :
    T.project hn i j '' T.tile t.val =
      Icc (A.lo hn i t.val) (A.hi hn i t.val) ×ˢ Icc (A.lo hn j t.val) (A.hi hn j t.val) := by
  obtain ⟨t,h⟩ := t
  rw [A.interval,A.interval]
  ext ⟨x,y⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,he⟩
      rw [A.project_eval hn t ha hb] at he
      exact ⟨⟨a,ha,congrArg Prod.fst he⟩,b,hb,congrArg Prod.snd he⟩
    · rintro ⟨⟨a,ha,rfl⟩,b,hb,rfl⟩
      exact ⟨_,⟨a,ha,b,hb,rfl⟩,A.project_eval hn t ha hb⟩
  · have e (z : ℂ) : T.project hn (A.V t) (A.U t) z =
        (T.project hn (A.U t) (A.V t) z).swap := rfl
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,he⟩
      rw [e,A.project_eval hn t ha hb] at he
      exact ⟨⟨b,hb,congrArg Prod.fst he⟩,a,ha,congrArg Prod.snd he⟩
    · rintro ⟨⟨b,hb,rfl⟩,a,ha,rfl⟩
      exact ⟨_,⟨a,ha,b,hb,rfl⟩,congrArg Prod.swap (A.project_eval hn t ha hb)⟩

/-- Cover and disjoint interiors for the actual images of the tiles,
with the degenerate projections omitted. -/
theorem projected_tiling (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (⋃ t : A.Pair i j, T.project hn i j '' T.tile t.val) = Icc 0 1 ×ˢ Icc 0 1 ∧
    Pairwise fun t s : A.Pair i j => Disjoint (interior (T.project hn i j '' T.tile t.val))
      (interior (T.project hn i j '' T.tile s.val)) := by
  simp_rw [A.project_tile hn]
  exact ⟨(A.square hn hij).cover,(A.square hn hij).apart⟩

private theorem active_tile_bound (hn : 3 ≤ n) (t : ι) {z : ℂ} (hz : z ∈ T.tile t) :
    T.project hn (A.U t) (A.V t) z ∈ Icc 0 1 ×ˢ Icc 0 1 := by
  rw [← (A.projected_tiling hn (A.distinct t)).1]
  exact mem_iUnion.mpr ⟨⟨t,Or.inl ⟨rfl,rfl⟩⟩,z,hz,rfl⟩

/- If an extra coordinate has no variation on a tile, it only contributes
one value. A connected image cannot extend beyond the closed unit interval
by finitely many such values. -/
include A in
private theorem range_bound (hn : 3 ≤ n) (i : Fin n) :
    (T.coord hn i).F '' frame (2*n) 1 ⊆ Icc 0 1 := by
  let X := (T.coord hn i).F
  let E := range (fun t => X (T.p t))
  have fin : E.Finite := finite_range _
  have outside : ∀ x ∈ X '' frame (2*n) 1, x ∉ Icc (0:ℝ) 1 → x ∈ E := by
    rintro _ ⟨z,hz,rfl⟩ h
    rw [← T.cover] at hz
    obtain ⟨t,ht⟩ := mem_iUnion.mp hz
    have hu : i ≠ A.U t := by rintro rfl; exact h (A.active_tile_bound hn t ht).1
    have hv : i ≠ A.V t := by rintro rfl; exact h (A.active_tile_bound hn t ht).2
    obtain ⟨a,ha,b,hb,rfl⟩ := ht
    exact ⟨t,by simp only [X,Coord.local_value _ t a b ha hb,A.delta_u hn,A.delta_v hn,
      hu,hv,↓reduceIte,mul_zero,add_zero]⟩
  have hconn : (X '' frame (2*n) 1).OrdConnected :=
    ((T.body (by omega)).convex.isPreconnected.image X (T.coord hn i).continuousOn).ordConnected
  have h0 : 0 ∈ X '' frame (2*n) 1 :=
    ⟨1,subset_convexHull ℝ _ (show (1:ℂ) ∈ crown (2*n) 1 from rfl),(T.coord hn i).start⟩
  intro x hx
  constructor
  · by_contra! h
    apply (Ioo_infinite h).not_finite
    exact fin.subset (fun y hy => outside y (hconn.out hx h0 (Ioo_subset_Icc_self hy))
      (fun h' => hy.2.not_ge h'.1))
  · by_contra! h
    apply (Ioo_infinite h).not_finite
    exact fin.subset (fun y hy => outside y (hconn.out h0 hx ⟨zero_le_one.trans hy.1.le,hy.2.le⟩)
      (fun h' => hy.1.not_ge h'.2))

end Axes

/-- The entire lifted polygon projects onto the unit square. -/
theorem project_frame (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    T.project hn i j '' frame (2*n) 1 = Icc 0 1 ×ˢ Icc 0 1 := by
  let A := T.axes hn
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨A.range_bound hn i ⟨z,hz,rfl⟩,A.range_bound hn j ⟨z,hz,rfl⟩⟩
  · rw [← (A.projected_tiling hn hij).1]
    exact iUnion_subset (fun t => image_mono (T.sub t.val))

/-- The lift uses units of one whole outer side on each coordinate axis. -/
def lift (hn : 3 ≤ n) (z : ℂ) (i : Fin n) := (T.coord hn i).F z

theorem lift_continuous (hn : 3 ≤ n) : ContinuousOn (T.lift hn) (frame (2*n) 1) :=
  continuousOn_pi.mpr fun i => (T.coord hn i).continuousOn

def reconstruct (v : Fin n → ℝ) : ℂ := ∑ i, v i • edge i

private theorem local_reconstruction (hn : 3 ≤ n) (t : ι) {z : ℂ} (hz : z ∈ T.tile t) :
    reconstruct (T.lift hn z) - z = reconstruct (T.lift hn (T.p t)) - T.p t := by
  let A := T.axes hn
  obtain ⟨a,ha,b,hb,rfl⟩ := hz
  simp only [reconstruct,lift,Coord.local_value _ t a b ha hb,A.delta_u hn,A.delta_v hn,
    add_smul,mul_ite,mul_zero,ite_smul,zero_smul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rw [A.u_eq,A.v_eq,smul_smul,smul_smul]
  abel

/-- The original displacement can be recovered by sending each lifted axis
back to its outer edge vector. -/
theorem lift_recover (hn : 3 ≤ n) {z : ℂ} (hz : z ∈ frame (2*n) 1) :
    reconstruct (T.lift hn z) = z - 1 := by
  let R (x : ℂ) := reconstruct (T.lift hn x) - x
  have one : (1:ℂ) ∈ frame (2*n) 1 := subset_convexHull ℝ _ (show (1:ℂ) ∈ crown (2*n) 1 from rfl)
  have h : R z = R 1 := by
    apply (T.body (by omega)).convex.isPreconnected.induction₂
      (fun x y => R x = R y) _ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hz one
    intro x _
    have ho := Lift.patch_open T.tile (fun t => (T.cell t).body.closed) x
    have hx : x ∈ Lift.patch T.tile x := fun _ h => h
    filter_upwards [eventually_mem_nhdsWithin,
      (ho.eventually_mem hx).filter_mono nhdsWithin_le_nhds] with y hy hpatch
    rw [← T.cover] at hy
    obtain ⟨t,ht⟩ := mem_iUnion.mp hy
    exact (T.local_reconstruction hn t (hpatch t ht)).trans (T.local_reconstruction hn t ht).symm
  have he : reconstruct (T.lift hn 1) = 0 := by simp [reconstruct,lift,Coord.start]
  unfold R at h
  rw [he] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem lift_injective (hn : 3 ≤ n) : InjOn (T.lift hn) (frame (2*n) 1) := by
  intro x hx y hy h
  have he := congrArg reconstruct h
  rwa [T.lift_recover hn hx,T.lift_recover hn hy,sub_left_inj] at he

end Paving
end Poly.HexStrip
