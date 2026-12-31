module

public import Poly.RotationHit

@[expose] public section

/-! After cancelling the isolated contact records, every side carries
the same endpoint equation. Its reflection reverses both the order and
the hands of the pieces. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex TriAxis Angular
open scoped Real ComplexConjugate Classical

variable {n k : ℕ} {D : Dissection n k} {P : Set ℂ} {c a : ℂ} {w : ℝ} {i : Fin k}

theorem record_flip (hn : 5 ≤ n) (hp : Region P) (hs : Symmetric n 0 P) (x : ℝ) :
    record (Hepta.flip P) (line n 1 (1-x)) (base n) =
    (Angular.reverse (step n+beta n) (record P (line n 1 x) (base n)).1,
      -(record P (line n 1 x) (base n)).2) := by
  have hn' : 0 < n := by omega
  have hr := root_mem hn'
  have hey (t : ℝ) : root n * conj (ray n t) = ray n (π-t) := by
    rw [conj_ray,ray,ray,← mul_assoc,root,← cis_add]
    congr 2
    unfold beta
    ring
  have he (u : ℂ) : tip (Hepta.flip P) (line n 1 (1-x)) u =
      -tip P (line n 1 x) (root n * conj u) := by
    rw [tip_flip,← tip_rotate hn' hs hr (conj _),line_mirror,sub_sub_cancel]
  have hp' : Region (Hepta.flip P) := hp.image conjLIE.toIsometryEquiv
  apply Prod.ext
  · apply series_ext
    intro t
    change (series _).coeff t = (-Y _ * TriAxis.rev (series _)).coeff t
    rw [neg_mul,AddMonoidAlgebra.coeff_neg,neg_apply,coeff_Y_mul,coeff_rev,neg_sub,
      series_coeff (rays_finite hp' (base_ne hn) _),series_coeff (rays_finite hp (base_ne hn) _),
      show step n + beta n = π by unfold beta; ring]
    have hiff : π-t ∈ Ioo (0:ℝ) π ↔ t ∈ Ioo (0:ℝ) π := by
      simp only [mem_Ioo]; constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Ioo (0:ℝ) π
    · rw [rays,rays,ite_eq_left ht,ite_eq_left (hiff.mpr ht),← ray,← ray,he,hey,Int.cast_neg]
    rw [rays,rays,ite_eq_right ht,ite_eq_right (mt hiff.mp ht),Int.cast_zero,neg_zero]
  have ht := hey 0
  rw [ray_zero,sub_zero,ray_pi] at ht
  change -tip _ _ _ = -(-tip _ _ _)
  rw [he,ht,tip_neg]

namespace Views
variable (V : Views D c w)

def signal (s : Bool) (x : ℝ) : V.Data :=
  V.packet (record (hand s V.tile) (line n 1 (x/w)) (base n))

theorem signal_short (hn : 5 ≤ n) (hw : w < 1) (s : Bool) : Short (V.signal s) := by
  intro x hx
  have he : line n 1 (x/w) ∉ hand s V.tile := by
    intro hm
    have hh := (line_mem hn (show (1:ℂ) ∈ crown n 1 from rfl) (x/w)).mp (V.hand_sub s hm)
    have ha := (le_div_iff₀ V.pos).mp hh.1
    rw [zero_mul] at ha
    have hb := (div_le_one V.pos).mp hh.2
    rcases hx with hx | hx <;> linarith
  rw [signal,rec_zero (hand_region _ V.tile_region) (base_ne hn) he,map_zero]

theorem signal_flip (hn : 5 ≤ n) (s : Bool) (x : ℝ) :
    Angular.reflect (step n) (V.chart_mirror hn) (V.signal s x) =
      V.signal (!s) (w-x) := by
  rw [signal,signal,hand_flip,sub_div,div_self V.pos.ne',
    record_flip hn (hand_region s V.tile_region) (hand_symmetric _ V.tile_symmetric)]
  rfl

theorem signal_side (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : V.OnSide a i)
    (x : ℝ) :
    V.packet (record (block D c w i) ((line n a x-D.f i c)/(w:ℂ)) (dir n a)) =
      V.signal (V.rev i) (x-V.start a i) := by
  have he : (line n a x-D.f i c)/(w:ℂ) = line n a ((x-V.start a i)/w) := by
    have he := V.side_point hn ha hi ((x-V.start a i)/w)
    rw [mul_div_cancel₀ _ V.pos.ne',add_sub_cancel] at he
    rw [← he,add_sub_cancel_left,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr V.pos.ne')]
  rw [he,V.aligned hi.1,line_mul n a,dir_mul n a,
    record_rotate (by omega : 0 < n) (hand_symmetric _ V.tile_symmetric) ha]
  rfl

theorem signal_off (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : ¬V.OnSide a i)
    (x : ℝ) :
    V.packet (record (block D c w i) ((line n a x-D.f i c)/(w:ℂ)) (dir n a)) = 0 := by
  let z := (line n a x-D.f i c)/(w:ℂ)
  by_cases hz : z ∈ block D c w i
  · have he : height (dir n a) (D.f i c + (w:ℂ)*z) = height (dir n a) a := by
      rw [show D.f i c + (w:ℂ)*z = line n a x from by
        unfold z; rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr V.pos.ne'),add_sub_cancel]]
      exact height_line ..
    exact (V.hit_of_mem hn ha hi (V.block_sub i hz) he).vanish hn ha
  have hp : Region (block D c w i) := view_region V.pos (D.region i) _
  rw [rec_zero hp (dir_ne hn (crown_ne ha (by omega) one_ne_zero)) hz,
    map_zero]

theorem equation (hn : 5 ≤ n) (ha : a ∈ crown n 1) (x : ℝ) :
    (∑ i ∈ V.along a, V.signal (V.rev i) (x-V.start a i)) = target V.left V.right x := by
  have he := congrArg V.packet (sum_records D V.sides V.pos c (line n a x)
    (dir_ne hn (crown_ne ha (by omega) one_ne_zero)))
  rw [map_sum,record_frame hn ha,← Finset.sum_subset (Finset.subset_univ (V.along a))
    (fun i _ hi => V.signal_off hn ha (fun h => hi (V.mem_along.mpr h)) x)] at he
  rw [Finset.sum_congr rfl (fun i hi => V.signal_side hn ha (V.mem_along.mp hi) x)] at he
  rw [he]
  unfold target
  split
  · rfl
  split
  · rw [map_neg]; rfl
  rw [map_zero]

theorem reflected (hn : 5 ≤ n) (ha : a ∈ crown n 1) (x : ℝ) :
    (∑ i ∈ V.along a, V.signal (!(V.rev i)) (x-(1-w-V.start a i))) =
      target V.left V.right x := by
  have he := congrArg (Angular.reflect (step n) (V.chart_mirror hn)) (V.equation hn ha (1-x))
  rw [map_sum,left,right,reflect_target] at he
  refine (Finset.sum_congr rfl ?_).trans he
  intro i _
  rw [V.signal_flip hn,show w-(1-x-V.start a i) = x-(1-w-V.start a i) by ring]

end Views
end Poly.Rotation
