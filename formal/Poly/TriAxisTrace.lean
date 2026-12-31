module

public import Poly.TriAxisJump

@[expose] public section

/-! On a supporting horizontal line the right-hand contact indicator is
locally constant on the right. Its left limit uses the opposite ray.
These facts are first proved for individual cells, then for finite unions. -/
noncomputable section
namespace Poly.TriAxis
open Set Hepta Complex Filter Topology

def point (t x : ℝ) : ℂ := ⟨x,t⟩

@[simp] theorem point_re (t x : ℝ) : (point t x).re = x := rfl
@[simp] theorem point_im (t x : ℝ) : (point t x).im = t := rfl

theorem point_inj (t : ℝ) : Function.Injective (point t) :=
  fun _ _ h => congrArg re h

private theorem point_cont (t : ℝ) : Continuous (point t) := by
  have he : point t = fun x : ℝ => (x:ℂ) + t*I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  fun_prop

variable {P : Set ℂ} {x y z t : ℝ}

private theorem between (hc : Convex ℝ P) (hx : point t x ∈ P) (hy : point t y ∈ P)
    (hxz : x < z) (hzy : z < y) : point t z ∈ P := by
  have hp : 0 < y-x := by linarith
  have h := hc.add_smul_sub_mem hx hy (t := (z-x)/(y-x))
    ⟨div_nonneg (by linarith) hp.le,(div_le_one hp).mpr (by linarith)⟩
  convert h using 1
  apply Complex.ext <;>
    simp only [point_re,point_im,add_re,add_im,smul_re,smul_im,sub_re,sub_im,smul_eq_mul]
  · rw [div_mul_cancel₀ _ hp.ne']
    ring
  · simp

private theorem ray_right (P : Set ℂ) (t x : ℝ) :
    Ray P (point t x) 2 ↔ point t x ∈ P ∧ ∃ y, x < y ∧ point t y ∈ P := by
  have he (a : ℝ) : point t x + a • (2:ℂ) = point t (x+a*2) := by
    apply Complex.ext <;> simp
  simp only [Ray,he]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,by linarith,h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨(y-x)/2,by linarith,by rwa [show x+(y-x)/2*2 = y by ring]⟩

private theorem ray_left (P : Set ℂ) (t x : ℝ) :
    Ray P (point t x) (-2) ↔ point t x ∈ P ∧ ∃ y, y < x ∧ point t y ∈ P := by
  have he (a : ℝ) : point t x + a • (-2:ℂ) = point t (x-a*2) := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  simp only [Ray,he]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,by linarith,h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨(x-y)/2,by linarith,by rwa [show x-(x-y)/2*2 = y by ring]⟩

private theorem pos_contact (hp : Cell P) (t x : ℝ) :
    Touch P (point t x) 2 (2*I) ↔
    (point t x ∈ P ∧ ∃ y, x < y ∧ point t y ∈ P) ∧ ∃ w ∈ P, t < w.im := by
  rw [touch_iff hp.body (left_ne two_ne_zero),left_side two_ne_zero,ray_right]
  simp [height_two,div_lt_div_iff_of_pos_right (zero_lt_two (α := ℝ))]

private theorem neg_contact (hp : Cell P) (t x : ℝ) :
    Touch P (point t x) (-2) (2*I) ↔
    (point t x ∈ P ∧ ∃ y, y < x ∧ point t y ∈ P) ∧ ∃ w ∈ P, t < w.im := by
  have he : -( (-2:ℂ) * I) = 2*I := by ring
  rw [← he,touch_iff hp.body (right_ne (neg_ne_zero.mpr two_ne_zero)),
    right_side (neg_ne_zero.mpr two_ne_zero),ray_left]
  simp [height_two,div_lt_div_iff_of_pos_right (zero_lt_two (α := ℝ))]

private theorem cell_contact_pos (hp : Cell P) (t x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, Touch P (point t y) 2 (2*I) ↔ Touch P (point t x) 2 (2*I) := by
  simp_rw [pos_contact hp]
  by_cases hx : point t x ∈ P
  · by_cases h : ∃ z, x < z ∧ point t z ∈ P
    · obtain ⟨z,hz,hz'⟩ := h
      filter_upwards [Ioo_mem_nhdsGT hz] with y hy
      have hy' := between hp.body.convex hx hz' hy.1 hy.2
      exact and_congr_left' (iff_of_true ⟨hy',z,hy.2,hz'⟩ ⟨hx,z,hz,hz'⟩)
    · filter_upwards [eventually_mem_nhdsWithin] with y hy
      have hn : point t y ∉ P := fun h' => h ⟨_,hy,h'⟩
      simp [hn,h]
  · have he : ∀ᶠ y in 𝓝 x, point t y ∉ P :=
      (hp.body.closed.isOpen_compl.preimage (point_cont t)).eventually_mem hx
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with y hy
    simp [hy,hx]

private theorem cell_contact_neg (hp : Cell P) (t x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, Touch P (point t y) 2 (2*I) ↔ Touch P (point t x) (-2) (2*I) := by
  simp_rw [pos_contact hp,neg_contact hp]
  by_cases hx : point t x ∈ P
  · by_cases h : ∃ z, z < x ∧ point t z ∈ P
    · obtain ⟨z,hz,hz'⟩ := h
      filter_upwards [Ioo_mem_nhdsLT hz] with y hy
      have hy' := between hp.body.convex hz' hx hy.1 hy.2
      exact and_congr_left' (iff_of_true ⟨hy',x,hy.2,hx⟩ ⟨hx,z,hz,hz'⟩)
    · filter_upwards [eventually_mem_nhdsWithin] with y hy
      have hn : point t y ∉ P := fun h' => h ⟨_,hy,h'⟩
      simp [hn,h]
  · have he : ∀ᶠ y in 𝓝 x, point t y ∉ P :=
      (hp.body.closed.isOpen_compl.preimage (point_cont t)).eventually_mem hx
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with y hy
    simp [hy,hx]

def trace (P : Set ℂ) (t x : ℝ) := bit (Touch P (point t x) 2 (2*I))

private theorem local_contact (hp : Region P) (t x : ℝ) (l : Filter ℝ) (d : ℂ)
    (hl : ∀ C, Cell C → ∀ᶠ y in l,
      Touch C (point t y) 2 (2*I) ↔ Touch C (point t x) d (2*I)) :
    ∀ᶠ y in l, trace P t y = bit (Touch P (point t x) d (2*I)) := by
  obtain ⟨K,hf,hk,rfl⟩ := hp
  have hh : ∀ᶠ y in l, ∀ C ∈ K,
      Touch C (point t y) 2 (2*I) ↔ Touch C (point t x) d (2*I) :=
    hf.eventually_all.mpr fun C hc => hl C (hk C hc)
  filter_upwards [hh] with y hy
  rw [trace,touch_sUnion hf,touch_sUnion hf]
  exact congrArg bit (propext (exists_congr fun C => and_congr_right (hy C)))

theorem trace_right (hp : Region P) (t x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, trace P t y = trace P t x :=
  local_contact hp t x _ 2 fun _ hc => cell_contact_pos hc t x

theorem trace_left (hp : Region P) (ht : ∀ z ∈ P, t ≤ z.im) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, trace P t y = trace P t x + tip P (point t x) 2 := by
  have h₁ : ¬ Touch P (point t x) 2 (-(2*I)) := by
    intro h
    obtain ⟨w,hw,he⟩ := (right_side two_ne_zero).mp (h.side (right_ne two_ne_zero))
    rw [height_two,height_two,point_im] at he
    linarith [ht w hw]
  have h₂ : ¬ Touch P (point t x) (-2) ((-2)*I) := by
    intro h
    have hd := neg_ne_zero.mpr (two_ne_zero (α := ℂ))
    obtain ⟨w,hw,he⟩ := (left_side hd).mp (h.side (left_ne hd))
    rw [height_neg,height_neg,height_two,height_two,point_im] at he
    linarith [ht w hw]
  filter_upwards [local_contact hp t x _ (-2) (fun _ hc => cell_contact_neg hc t x)] with y hy
  rw [hy,trace,tip,jump,jump,bit_false h₁,bit_false h₂,neg_mul,neg_neg]
  abel

theorem trace_ray (hp : Region P) (hx : trace P t x ≠ 0) :
    point t x ∈ P ∧ ∃ y, x < y ∧ point t y ∈ P := by
  have h : Touch P (point t x) 2 (2*I) := by_contra fun hn => hx (bit_false hn)
  exact (ray_right P t x).mp (h.ray hp.closed)

end Poly.TriAxis
