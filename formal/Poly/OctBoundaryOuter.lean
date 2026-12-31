module

public import Poly.OctBoundaryGlobal

@[expose] public section

/-! Exact ordered transport across an entire supporting side, and both
traces of every row. No common subdivision of the sides is assumed. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} {G : Type} [Group G]
  (O : OddData D) (g : Dir → G)

open Complex Filter Topology

private theorem low_not_interior {S : Set ℂ} {z w : ℂ} (hw : w ≠ 0) (h : Low S z w) :
    z ∉ interior S := by
  intro hz
  obtain ⟨t,ht,htz⟩ := (eventually_mem_nhdsWithin.and
    ((tend_line z (-(w*I))).eventually (isOpen_interior.eventually_mem hz))).exists
  have hs := h _ (interior_subset htz)
  have he : height w (w*I) = 1 := by
    change (w*I/w).im = 1
    rw [mul_comm,mul_div_cancel_right₀ _ hw,I_im]
  rw [map_add,map_smul,map_neg,he,smul_eq_mul] at hs
  linarith [show 0 < t from ht]

theorem full_side (hf : Flat O g) {F : ℂ → G} (hF : Agrees O g F) {p w : ℂ}
    (hp : p ∈ frame 8 1) (hq : p+w ∈ frame 8 1)
    (hw : w ≠ 0) (hl : Low (frame 8 1) p w) (i : Dir) (hd : height (edge i) w = 0) :
    (F p)⁻¹ * F (p+w) = travel D g i p (p+w) := by
  let S := segment ℝ p (p+w)
  have hs : S ⊆ frame (2*4) 1 := (convex_convexHull ℝ _).segment_subset hp hq
  have low (z) (hz : z ∈ S) : Low (frame 8 1) z w := by
    rw [show S = _ from segment_eq_image' ℝ p (p+w),add_sub_cancel_left] at hz
    obtain ⟨a,_,rfl⟩ := hz
    intro v hv
    rw [height_line]
    exact hl v hv
  have eqh (z) (hz : z ∈ S) : height (edge i) z = height (edge i) p := by
    rw [show S = _ from segment_eq_image' ℝ p (p+w),add_sub_cancel_left] at hz
    obtain ⟨a,_,rfl⟩ := hz
    rw [map_add,map_smul,hd,smul_zero,add_zero]
  have hv : IsPreconnected S := (convex_segment (𝕜 := ℝ) p (p+w)).isPreconnected
  refine hv.induction₂ (fun a b => (F a)⁻¹ * F b = travel D g i a b) ?_ ?_ ?_
    (left_mem_segment ..) (right_mem_segment ..)
  · intro a ha
    have ho := Lift.patch_open R.T.tile (fun t => (R.T.cell t).body.closed) a
    have he : a ∈ Lift.patch R.T.tile a := fun _ h => h
    filter_upwards [eventually_mem_nhdsWithin,
      (ho.eventually_mem he).filter_mono nhdsWithin_le_nhds] with b hb hb'
    by_cases hab : a = b
    · rw [hab,inv_mul_cancel,travel_self]
    have hbu := hs hb
    rw [← R.T.cover] at hbu
    obtain ⟨t,hbt⟩ := mem_iUnion.mp hbu
    have hat := hb' t hbt
    have hm : (1/2:ℝ) • (a+b) ∈ S := by
      rw [smul_add]
      exact convex_segment (𝕜 := ℝ) p (p+w) ha hb (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨d,h,h'⟩ := arc O g hf hat hbt hab (exposed_outer t (low_not_interior hw (low _ hm)))
    have hi : height (edge i) (b-a) = 0 := by rw [map_sub,eqh b hb,eqh a ha,sub_self]
    rw [hF t a hat b hbt,h',unique_dir hab h hi]
  · intro a b c _ _ _ h₁ h₂
    rw [← travel_chain D g i a b c,← h₁,← h₂,mul_assoc,mul_inv_cancel_left]
  · intro a b _ _ h
    rw [← travel_rev D g i a b,← h,mul_inv_rev,inv_inv]

theorem root_side (hf : Flat O g) {F : ℂ → G} (hF : Agrees O g F)
    (i : Dir) {x : ℂ} (hx : x ∈ crown 8 1) (hd : height (edge i) (dir 8 x) = 0) :
    (F x)⁻¹ * F (x * root 8) = travel D g i x (x * root 8) := by
  have he := full_side O g hf hF (subset_convexHull ℝ _ hx)
    (by rw [add_dir]; exact subset_convexHull ℝ _ (next_mem hx (by decide)))
    (dir_ne (by decide) (crown_ne hx (by decide) one_ne_zero))
    (side_low (by decide) one_ne_zero hx) i hd
  rwa [add_dir] at he

structure Edges (R : Rows 4 k m) (f : Dir → ℂ → ℂ → Prop) : Prop where
  start : ∀ s, f (R.axis s) (R.vertex s 0) (R.vertex s 0 + R.sweep s)
  finish : ∀ s, f (R.axis s) (R.vertex s m) (R.vertex s m + R.sweep s)
  left : ∀ s (l : Fin m), f (R.A.V (s,l)) (R.vertex s l.val) (R.vertex s (l.val+1))
  right : ∀ s (l : Fin m), f (R.A.V (s,l)) (R.vertex s l.val + R.sweep s)
      (R.vertex s (l.val+1) + R.sweep s)
  front : ∀ i, f i (root 8 ^ i.val) (root 8 ^ (i.val+1))
  back : ∀ i, f i (-(root 8 ^ i.val)) (-(root 8 ^ (i.val+1)))

theorem Edges.imp {f f' : Dir → ℂ → ℂ → Prop} (E : Edges R f)
    (h : ∀ d x y, f d x y → f' d x y) : Edges R f' where
  start s := h _ _ _ (E.start s)
  finish s := h _ _ _ (E.finish s)
  left s l := h _ _ _ (E.left s l)
  right s l := h _ _ _ (E.right s l)
  front i := h _ _ _ (E.front i)
  back i := h _ _ _ (E.back i)

theorem corner_mem (R : Rows 4 k m) (i : Index k m) :
    R.T.p i + R.T.v i + R.T.u i ∈ R.T.tile i := by
  rw [add_right_comm]
  exact (para_vertices _ _ _).2.2.2

theorem transport (hf : Flat O g) :
    ∃ F : ℂ → G, Edges R (fun i x y => (F x)⁻¹ * F y = travel D g i x y) := by
  obtain ⟨F,hF⟩ := potential O g hf
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · intro s
    rw [step_wide,R.vertex_zero,base,sweep,hF (s,R.first) _ (para_vertices _ _ _).1 _
      (para_vertices _ _ _).2.1,cornerA,cornerB]
    simp only [first,run_zero,mul_one,inv_one,one_mul]
  · intro s
    have hl : R.last.val+1 = m := by change m-1+1=m; have := R.hm; omega
    rw [step_wide,R.vertex_last,tipEnd,sweep,R.same s R.first R.last,
      hF (s,R.last) _ (para_vertices _ _ _).2.2.1 _ (corner_mem _ _),cornerC,cornerD]
    simp only [hl,hf s,inv_mul_cancel_left]
  · intro s l
    rw [step_leg O,R.vertex_at,R.vertex_next,hF (s,l) _ (para_vertices _ _ _).1 _
      (para_vertices _ _ _).2.2.1,cornerA,cornerC,run_next,inv_mul_cancel_left]
  · intro s l
    rw [step_other O,R.vertex_at,R.vertex_next,sweep,R.same s R.first l,
      hF (s,l) _ (para_vertices _ _ _).2.1 _ (corner_mem _ _),cornerB,cornerD,
      run_next,← mul_assoc (wide D g s),inv_mul_cancel_left]
  · intro i
    rw [pow_succ]
    exact root_side O g hf hF i (root_vertex R.hn i.val) (height_self _)
  · intro i
    rw [pow_succ,← neg_mul]
    have hx : -(root 8^i.val) ∈ crown 8 1 := by
      change (-(root 8^i.val))^(2*4) = 1^(2*4)
      rw [(even_two_mul 4).neg_pow]
      exact root_vertex R.hn i.val
    apply root_side O g hf hF i hx
    rw [dir,neg_mul,map_neg,show root 8 ^ i.val * (root 8 - 1) = edge i from rfl,
      height_self,neg_zero]

end Poly.HexStrip.Rows.Oct
