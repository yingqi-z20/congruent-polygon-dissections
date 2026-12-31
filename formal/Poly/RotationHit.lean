module

public import Poly.RotationLabels

@[expose] public section

/-! An isolated contact has one normalized vertex and a unique angle
strictly between zero and the exterior angle. Its entire endpoint
record is the translate of one of the two corner records. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex TriAxis Angular
open scoped Real ComplexConjugate Classical

variable {n k : ℕ} {D : Dissection n k} {c a z : ℂ} {w θ : ℝ} {i : Fin k}

theorem turn_height {a z : ℂ} (hn : 5 ≤ n) (_ha : a ≠ 0) :
    height (dir n a) (dir n z) = (z/a).im := by
  change (dir n z / dir n a).im = _
  rw [dir_mul n z,dir_mul n a,← base,mul_div_mul_right _ _ (base_ne hn)]

theorem cis_arg {u : ℂ} (hu : ‖u‖ = 1) : cis u.arg = u := by
  have he := norm_mul_exp_arg_mul_I u
  rwa [hu,ofReal_one,one_mul] at he

namespace Views
variable (V : Views D c w)

/-- A contact with no side of the hull on the supporting line. The
witness z is expressed relative to the piece's centre and scale. -/
structure Hit (a : ℂ) (i : Fin k) (z : ℂ) : Prop where
  off : ¬ V.OnSide a i
  vertex : z ∈ crown n (V.angle i)
  level : height (dir n a) (D.f i c + (w:ℂ)*z) = height (dir n a) a

def touches (a : ℂ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ z, V.Hit a i z)

@[simp] theorem mem_touches : i ∈ V.touches a ↔ ∃ z, V.Hit a i z := by simp [touches]

theorem hit_of_mem (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : ¬V.OnSide a i)
    (hz : z ∈ frame n (V.angle i)) (he : height (dir n a) (D.f i c + (w:ℂ)*z) =
      height (dir n a) a) : V.Hit a i z := ⟨hi,(V.contact_unique hn ha hi hz he).1,he⟩

theorem block_vertex (hz : z ∈ crown n (V.angle i)) :
    ∃ u : Circle, (u:ℂ) = z ∧ block D c w i = turn u (hand (V.rev i) V.tile) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) V.sides
  let u : Circle := ⟨z,by
    change z ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact crown_unit hn (Circle.norm_coe _) hz⟩
  have he : (↑(u / V.angle i):ℂ) ∈ crown n 1 :=
    crown_div (Circle.coe_ne_zero _) hz (show (V.angle i:ℂ) ∈ crown n (V.angle i) from rfl)
  have ht := centered_turn (hand_symmetric (V.rev i) V.tile_symmetric) hn he
  exact ⟨u,rfl,(V.pose i).trans (by
    conv_lhs => rhs; rw [← ht]
    rw [turn_turn,mul_div_cancel])⟩

variable {V}

theorem Hit.unique (h : V.Hit a i z) (hn : 5 ≤ n) (ha : a ∈ crown n 1)
    {y : ℂ} (g : V.Hit a i y) : y=z := by
  have hz := subset_convexHull ℝ _ h.vertex
  have h0 := V.contact_unique hn ha h.off hz h.level
  apply h0.2 y (subset_convexHull ℝ _ g.vertex)
  have he := g.level.trans h.level.symm
  rwa [← real_smul,← real_smul,map_add,map_add,map_smul,map_smul,add_right_inj,smul_eq_mul,
    smul_eq_mul,mul_right_inj' V.pos.ne'] at he

theorem Hit.higher (h : V.Hit a i z) (hn : 5 ≤ n) (ha : a ∈ crown n 1) (b : Bool) :
    0 < height (dir n a) (out n b z) := by
  have hn' : 0 < n := by omega
  have hz := subset_convexHull ℝ _ h.vertex
  have hz' := crown_ne h.vertex hn' (Circle.coe_ne_zero _)
  have hy := subset_convexHull ℝ _ (adj_mem h.vertex hn' b)
  rw [out,map_sub,sub_pos]
  refine (V.contact_low hn ha hz h.level _ hy).lt_of_ne ?_
  exact fun he => adj_ne hn hz' b ((V.contact_unique hn ha h.off hz h.level).2 _ hy he.symm)

theorem Hit.angle (h : V.Hit a i z) (hn : 5 ≤ n) (ha : a ∈ crown n 1) :
    ∃ θ ∈ Ioo (0:ℝ) (step n), z = a*cis θ := by
  have hn' : 0 < n := by omega
  have ha' := crown_ne ha hn' one_ne_zero
  have h₀ := h.higher hn ha true
  have h₁ := h.higher hn ha false
  rw [out_true,turn_height hn ha'] at h₀
  rw [back_dir hn',map_neg,turn_height hn ha',neg_pos] at h₁
  have hu : ‖z/a‖ = 1 := by
    rw [norm_div,crown_unit hn' norm_one ha,crown_unit hn' (Circle.norm_coe _) h.vertex,div_one]
  let t := (z/a).arg
  have he : cis t = z/a := cis_arg hu
  have ht : 0 < t := (arg_nonneg_iff.mpr h₀.le).lt_of_ne (fun h' => h₀.ne' (by
    rw [← he,← show 0 = t from h',cis_zero,one_im]))
  refine ⟨t,⟨ht,?_⟩,by rw [he,mul_div_cancel₀ _ ha']⟩
  by_contra! hh
  have hm := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hh)
    (by have ht' : t ≤ π := arg_le_pi _; linarith [(beta_bounds hn).1])
  have he' : 0 ≤ (cis (t-step n)).im := by rw [cis,exp_ofReal_mul_I_im]; exact hm
  rw [cis_sub,he,← root,div_eq_mul_inv _ (root n),div_mul_eq_mul_div] at he'
  exact h₁.not_ge he'

theorem Hit.tip (h : V.Hit a i z) (ha : a ≠ 0) (he : z = a * cis θ) (t : ℝ) :
    Hepta.tip (block D c w i) z (cis t * dir n a) =
      Hepta.tip (hand (V.rev i) V.tile) 1 (ray n (t-θ)) := by
  obtain ⟨u,hu,hb⟩ := V.block_vertex h.vertex
  rw [hb,tip_turn,hu,div_self (hu ▸ Circle.coe_ne_zero _),he,dir_mul n a,ray,cis_sub,base]
  congr 1
  have ht := cis_ne θ
  field_simp

theorem Hit.oblique (h : V.Hit a i z) (hn : 5 ≤ n) (ha : a ∈ crown n 1)
    (ht : θ ∈ Ioo (0:ℝ) (step n)) (he : z = a*cis θ) (t : ℝ) :
    rays (block D c w i) z (dir n a) t = half (hand (V.rev i) V.tile) 1 (base n) (t-θ) := by
  have hp := hand_region (V.rev i) V.tile_region
  have hs := V.hand_sub (V.rev i)
  rw [rays]
  split
  · next h' =>
      rw [h.tip (crown_ne ha (by omega) one_ne_zero) he,angle_at_zero hn hp.closed hs
        (by linarith [h'.1,ht.2]) (by linarith [h'.2,ht.1])]
  next h' =>
    symm
    by_contra hne
    obtain ⟨l,r⟩ := half_supported hn hp.closed hs hne
    unfold beta at r
    exact h' ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem Hit.horizontal (h : V.Hit a i z) (hn : 5 ≤ n) (ha : a ∈ crown n 1) :
    Hepta.tip (block D c w i) z (dir n a) = 0 := by
  obtain ⟨θ,hθ,he⟩ := h.angle hn ha
  have hp := hand_region (V.rev i) V.tile_region
  have ht := h.tip (crown_ne ha (by omega) one_ne_zero) he 0
  rw [cis_zero,one_mul,← angle_at_zero hn hp.closed (V.hand_sub _) (by linarith [hθ.2])
    (by linarith [hθ.1,Real.pi_pos]),half,ite_eq_right
      (show 0-θ ∉ Ico (0:ℝ) π from fun h => by linarith [h.1,hθ.1])] at ht
  exact ht

theorem Hit.record (h : V.Hit a i z) (hn : 5 ≤ n) (ha : a ∈ crown n 1)
    (ht : θ ∈ Ioo (0:ℝ) (step n)) (he : z = a*cis θ) :
    Rotation.record (block D c w i) z (dir n a) = (Y θ * V.chart (V.rev i),0) := by
  rw [Rotation.record,h.horizontal hn ha,neg_zero]
  congr 1
  apply series_ext
  intro t
  have hp : Region (block D c w i) := view_region V.pos (D.region i) _
  have hd := dir_ne hn (crown_ne ha (by omega) one_ne_zero)
  rw [series_coeff (rays_finite hp hd z),coeff_Y_mul,V.coeff_chart hn,h.oblique hn ha ht he]

theorem Hit.vanish (h : V.Hit a i z) (hn : 5 ≤ n) (ha : a ∈ crown n 1) :
    V.packet (Rotation.record (block D c w i) z (dir n a)) = 0 := by
  obtain ⟨θ,hθ,he⟩ := h.angle hn ha
  rw [h.record hn ha hθ he]
  apply Prod.ext
  · apply (QuotientAddGroup.eq_zero_iff _).mpr
    have h' := in_contacts (A := V.chart false) (B := V.chart true) hθ.1 hθ.2 (V.rev i)
    cases hrev : V.rev i <;> rw [hrev] at h' <;> exact h'
  rfl

end Views
end Poly.Rotation
