module

public import Poly.RotationContact
public import Poly.HexPlaneTipBase
public import Hepta.Exterior

@[expose] public section

/-! Boundary probes commute with local normalization. A generic occupied
vertex of the hull looks exactly like the hull when the outer corners
are singly covered. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex Filter
open scoped ComplexConjugate Topology

variable {n k : ℕ} {P Q : Set ℂ} {D : Dissection n k} {c z d : ℂ} {w : ℝ} {i : Fin k}

theorem probe_le (z d e : ℂ) : probe z d e ≤ 𝓝 z := by
  intro S hS
  obtain ⟨T,hT,hopen,hz⟩ := mem_nhds_iff.mp hS
  change ∀ᶠ x in probe z d e, x ∈ S
  rw [probe,eventually_bind]
  filter_upwards [(tend_line z d).eventually (hopen.eventually_mem hz)] with a ha
  rw [eventually_map]
  exact ((tend_line _ e).eventually (hopen.eventually_mem ha)).mono fun _ h => hT h

theorem tip_local (he : ∀ᶠ x in 𝓝 z, x ∈ P ↔ x ∈ Q) (d : ℂ) :
    tip P z d = tip Q z d := by
  have hm (v e : ℂ) : Touch P z v e ↔ Touch Q z v e :=
    ⟨fun h => h.mp ((he.filter_mono (probe_le _ _ _)).mono fun _ hx => hx.mp),
     fun h => h.mp ((he.filter_mono (probe_le _ _ _)).mono fun _ hx => hx.mpr)⟩
  simp only [tip,jump,hm]

theorem touch_view (P : Set ℂ) (c : ℂ) (w : ℝ) (z d e : ℂ) :
    Touch P (c + (w:ℂ)*z) ((w:ℂ)*d) ((w:ℂ)*e) ↔ Touch (view c w P) z d e := by
  have he (a b : ℝ) : c + (w:ℂ)*z + a • ((w:ℂ)*d) + b • ((w:ℂ)*e) =
      c + (w:ℂ)*(z + a • d + b • e) := by
    simp only [real_smul]
    ring
  simp only [Touch,probe,frequently_bind,frequently_map,view,mem_ofPred_eq,he]

theorem tip_view (P : Set ℂ) (c : ℂ) (w : ℝ) (z d : ℂ) :
    tip P (c + (w:ℂ)*z) ((w:ℂ)*d) = tip (view c w P) z d := by
  simp only [tip,jump,← mul_neg,mul_assoc,touch_view]

theorem tip_at_view (hw : 0 < w) (P : Set ℂ) (c z d : ℂ) :
    tip P z ((w:ℂ)*d) = tip (view c w P) ((z-c)/(w:ℂ)) d := by
  rw [← tip_view,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hw.ne'),add_sub_cancel]

theorem tip_neg (P : Set ℂ) (z d : ℂ) : tip P z (-d) = tip P z d := by
  rw [tip,neg_neg,add_comm,tip]

theorem touch_flip (P : Set ℂ) (z d e : ℂ) :
    Touch (Hepta.flip P) z d e ↔ Touch P (conj z) (conj d) (conj e) := by
  have he (x : ℂ) : x ∈ Hepta.flip P ↔ conj x ∈ P := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [conj_conj]
    exact fun h => ⟨_,h,conj_conj x⟩
  simp only [Touch,probe,frequently_bind,frequently_map,he,map_add,real_smul,map_mul,conj_ofReal]

theorem tip_flip (P : Set ℂ) (z d : ℂ) :
    tip (Hepta.flip P) z d = -tip P (conj z) (conj d) := by
  simp only [tip,jump,touch_flip,map_neg,map_mul,conj_I,mul_neg,neg_neg]
  abel

theorem tip_rotate (hn : 0 < n) (hs : Symmetric n 0 P) {a : ℂ} (ha : a ∈ crown n 1)
    (z d : ℂ) : tip P (a*z) (a*d) = tip P z d := by
  let u : Circle := ⟨a,by
    change a ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact crown_unit hn norm_one ha⟩
  have he := tip_turn P u (a*z) (a*d)
  rw [centered_turn hs hn (x := u) ha] at he
  have ha' := crown_ne ha hn one_ne_zero
  simpa only [show (u:ℂ) = a from rfl,mul_div_cancel_left₀ _ ha'] using he

theorem frameBody (hn : 3 ≤ n) (u : Circle) : Body (frame n u) := by
  let i : Fin n := ⟨0,by omega⟩
  exact frame_body (by omega) ((sector_cell hn i).thick.mono
    (interior_mono (sec_sub_frame hn i))) _

theorem unitBody (hn : 3 ≤ n) : Body (frame n 1) := frameBody hn 1

/-- A simultaneous change of the direction scale in the endpoint identity. -/
theorem sum_tips (D : Dissection n k) (hn : 3 ≤ n) (hw : 0 < w) (c z : ℂ)
    (hd : d ≠ 0) :
    (∑ i, tip (block D c w i) ((z-D.f i c)/(w:ℂ)) d) = tip (frame n 1) z d := by
  simp only [block,← tip_at_view hw]
  rw [sum_tip D.part D.region D.apart D.cover z (mul_ne_zero (ofReal_ne_zero.mpr hw.ne') hd),
    ← real_smul,HexStrip.tip_scale (unitBody hn) hd z hw.ne']

namespace Views
variable (V : Views D c w)

theorem filled (hs : Single D 1) (hz : z ∈ crown n (V.angle i)) :
    ∀ᶠ x in 𝓝 z, x ∈ block D c w i ↔ x ∈ frame n (V.angle i) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) V.sides
  have hm : D.f i c + (w:ℂ)*z ∈ convexHull ℝ (D.part i) := by
    change z ∈ view (D.f i c) w (convexHull ℝ (D.part i))
    rw [← view_hull V.pos,← block,V.block_hull]
    exact subset_convexHull ℝ _ hz
  have hd : dist (D.f i c + (w:ℂ)*z) (D.f i c) = w := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,crown_unit hn (Circle.norm_coe _) hz,
      mul_one,Complex.norm_real,Real.norm_of_nonneg V.pos.le]
  have ht : Continuous (fun x => D.f i c + (w:ℂ)*x) := by fun_prop
  have he := V.toConfiguration.filled (show (1:ℂ) ∈ crown n 1 from rfl) hs hm hd
  filter_upwards [(ht.tendsto z).eventually he] with x hx
  refine ⟨fun h => V.block_sub i h,fun h => hx ?_⟩
  rwa [← V.block_hull,block,view_hull V.pos] at h

end Views
end Poly.Rotation
