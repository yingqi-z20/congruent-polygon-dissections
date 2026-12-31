module

public import Poly.SignedFlowMass

@[expose] public section

/-! Obtain the required nearby anchor from the step parameters. For
orders divisible by four the triangle with vertices 0, 1 and I lies
in the polygon. Coordinate reduction modulo 1/(2q) lands there and
uses a fixed finite list of shifts on every bounded disk. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex Winding
open scoped Classical

variable {m n p q : ℕ} {s : ℂ}

private theorem root_four : root 4 = I := by
  have h : root 4^2 = I^2 := by
    rw [I_sq]
    exact Boards.Mesh.half_power (by decide) (by decide)
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right
  intro he
  have hp := sec_root_im_pos (n := 4) (by decide)
  norm_num [he] at hp

private theorem quarter_triangle (hn : 3 ≤ n) (hd : 4 ∣ n) :
    tri 0 1 I ⊆ frame n 1 := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ (rfl|rfl|rfl)
  · exact sec_origin_mem hn
  · exact subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl)
  · apply subset_convexHull ℝ (crown n 1)
    change I^n = (1:ℂ)^n
    obtain ⟨a,rfl⟩ := hd
    rw [pow_mul,I_pow_four,one_pow,one_pow]

private def delta (t : ℝ) (v : ℤ × ℤ) :=
  -((v.1:ℂ)*(t:ℂ) + (v.2:ℂ)*(I*(t:ℂ)))

private theorem reduce {t : ℝ} (ht : 0 < t) (h : t ≤ 1/2) (z : ℂ) :
    z + delta t (⌊z.re/t⌋,⌊z.im/t⌋) ∈ tri 0 1 I := by
  have hc (x : ℝ) : 0 ≤ x - ⌊x/t⌋*t ∧ x - ⌊x/t⌋*t ≤ 1/2 := by
    have h₁ := (le_div_iff₀ ht).mp (Int.floor_le (x/t))
    have h₂ := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x/t))
    constructor <;> linarith
  have hr := hc z.re
  have hi := hc z.im
  apply (mem_tri (a := 0) (b := 1) (c := I) (by simp [det])).mpr
  simp [delta,det]
  constructor
  · linarith
  · constructor <;> linarith

private theorem delta_mem {t : ℝ} (ht : (t:ℂ) ∈ lattice m s) (hm : 0 < m) (hd : 4 ∣ m)
    (v : ℤ × ℤ) : delta t v ∈ lattice m s := by
  have hI : I ∈ coeff m := root_four ▸ coeff_mono hm hd (root_mem 4)
  have hu := (lattice_stable m s).mul hI ht
  simpa only [delta,zsmul_eq_mul] using (lattice m s).neg_mem
    ((lattice m s).add_mem ((lattice m s).zsmul_mem ht v.1) ((lattice m s).zsmul_mem hu v.2))

theorem nearby_grid {t : ℝ} (ht : 0 < t) (h : t ≤ 1/2) (ha : (t:ℂ) ∈ lattice m s)
    (hm : 0 < m) (hd : 4 ∣ m) (M : ℝ) :
    ∃ k : ℕ, ∀ {n p q : ℕ} (G : Graph n p q), G.s = s → m ∣ n →
      ∀ x, ‖x‖ ≤ M → ∃ d ∈ G.disk k, x+d ∈ frame n 1 := by
  let A := Finset.Icc ⌊-M/t⌋ ⌊M/t⌋
  let D := A ×ˢ A
  choose w hw using fun v : D => Uniform.word_exists (delta_mem ha hm hd v.val)
  refine ⟨∑ v, (w v).length,?_⟩
  intro n p q G hs hn x hx
  have hA (u : ℝ) (hu : |u| ≤ ‖x‖) : ⌊u/t⌋ ∈ A := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hu.trans hx)
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right h₁ ht.le),
       Int.floor_mono (div_le_div_of_nonneg_right h₂ ht.le)⟩
  let v : D := ⟨(⌊x.re/t⌋,⌊x.im/t⌋),Finset.mem_product.mpr
    ⟨hA _ (abs_re_le_norm x),hA _ (abs_im_le_norm x)⟩⟩
  refine ⟨delta t v.val,?_,quarter_triangle G.hn (hd.trans hn) (reduce ht h x)⟩
  have h₀ : 0 < n := lt_of_lt_of_le (by decide) G.hn
  have h₁ := Graph.disk_word (G := G) _ (Uniform.route_index h₀ m 0 (w v))
  rw [hs,Uniform.route_value h₀ hn,pow_zero,one_mul,hw] at h₁
  apply Graph.disk_mono h₁
  simp only [Uniform.route,List.length_map]
  exact Finset.single_le_sum (fun x _ => Nat.zero_le (w x).length) (Finset.mem_univ v)

theorem nearby (hq : 0 < q) (ha : small q ∈ lattice m s)
    (hm : 0 < m) (hd : 4 ∣ m) (M : ℝ) :
    ∃ k : ℕ, ∀ {n p : ℕ} (G : Graph n p q), G.s = s → m ∣ n →
      ∀ x, ‖x‖ ≤ M → ∃ d ∈ G.disk k, x+d ∈ frame n 1 := by
  let t := (2*(q:ℝ))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by
    rw [show t = 1/(2*(q:ℝ)) from (one_div _).symm]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [show (1:ℝ) ≤ q by exact_mod_cast hq]
  have he : (t:ℂ) = small q := by simp [t,small]
  obtain ⟨k,hk⟩ := nearby_grid ht ht' (by rwa [he] : (t:ℂ) ∈ lattice m s) hm hd M
  exact ⟨k,fun G => hk G⟩

end Poly.Signed.Flow
