module

public import Poly.FiveCorners

@[expose] public section

/-! Uniqueness of the mirror in the corollary of 五等分的六点检验.md.
A stabilizing rotation of order larger than the number of pieces
forces a common centre. The proof uses two vertices on a single orbit
with the same owner. No classification of partner pairs is assumed. -/

noncomputable section
namespace Poly
open Set Hepta Complex
open scoped ComplexConjugate

namespace FiveCorners

variable {n k : ℕ} {u v x y : ℂ} {P : Set ℂ}

private theorem root_power (hu : u ∈ crown n 1) (j : ℕ) : u^j ∈ crown n 1 := by
  change (u^j)^n = 1^n
  rw [← pow_mul,mul_comm,pow_mul,show u^n = 1^n from hu,one_pow,one_pow]

private theorem root_conj (hu : u ∈ crown n 1) : conj u ∈ crown n 1 := by
  change (conj u)^n = 1^n
  rw [← map_pow,show u^n = 1^n from hu,one_pow,map_one]

private theorem stable_power (h : MapsTo (u * ·) P P) (j : ℕ) : MapsTo (u^j * ·) P P := by
  intro x hx
  induction j with
  | zero => simpa
  | succ j ih => simpa only [pow_succ',mul_assoc] using h ih

private theorem stable_conj (hn : 0 < n) (hu : u ∈ crown n 1)
    (h : MapsTo (u * ·) P P) : MapsTo (conj u * ·) P P := by
  have he : conj u = u^(n-1) := by
    apply mul_left_cancel₀ (crown_ne hu hn one_ne_zero)
    rw [unit_prod (crown_unit hn norm_one hu),← pow_succ',Nat.sub_add_cancel hn]
    exact (one_pow n).symm.trans (Eq.symm hu)
  rw [he]
  exact stable_power h _

private theorem stable_average (hn : 0 < n) (hu : u ∈ crown n 1) (hne : u ≠ 1)
    (h : MapsTo (u * ·) P P) (hx : x ∈ P) (hx' : x ∈ crown n 1) :
    (0:ℂ) ∈ convexHull ℝ (P ∩ crown n 1) := by
  have ht : (∑ _j ∈ Finset.range n, (n:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel₀]
    positivity
  have hz (j : ℕ) (_ : j ∈ Finset.range n) :
      u^j*x ∈ convexHull ℝ (P ∩ crown n 1) :=
    subset_convexHull ℝ _ ⟨stable_power h j hx,crown_mul (root_power hu j) hx'⟩
  have havg := (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ht hz
  rwa [← Finset.smul_sum,← Finset.sum_mul,geom_sum_eq hne,
    show u^n = 1^n from hu,one_pow,sub_self,zero_div,zero_mul,smul_zero] at havg

private theorem stable_image (hn : 0 < n) (hu : u ∈ crown n 1)
    (h : MapsTo (u * ·) P P) (g : Iso) (hx : x ∈ g '' P) :
    g 0 + u*(x - g 0) ∈ g '' P := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨a,b,he⟩ := iso_form g
  cases b
  · refine ⟨_, h hx, ?_⟩
    rw [he (u*x),he x]
    simp only [Bool.false_eq_true,ite_false]
    ring
  · refine ⟨_,stable_conj hn hu h hx,?_⟩
    rw [he (conj u*x),he x]
    simp only [ite_true,map_mul,conj_conj]
    ring

private theorem unit_midpoint (hy : ‖y‖ = 1) (ha : ‖y+x‖ ≤ 1) (hb : ‖y-x‖ ≤ 1) : x = 0 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Complex.sq_norm,normSq_add,← Complex.sq_norm y,hy] at h₁
  rw [Complex.sq_norm,normSq_sub,← Complex.sq_norm y,hy] at h₂
  exact normSq_eq_zero.mp (le_antisymm (by linarith) (normSq_nonneg _))

private theorem stable_center (hn : 0 < n) (hu : u ∈ crown n 1) (hne : u ≠ 1)
    (h : MapsTo (u * ·) P P) (g : Iso) (hsub : g '' P ⊆ frame n 1)
    (hx : x ∈ g '' P) (hy : u*x ∈ g '' P) (hy' : u*x ∈ crown n 1) : g 0 = 0 := by
  have huh := crown_unit hn norm_one hu
  have h₁ := frame_norm_le hn (hsub (stable_image hn hu h g hx))
  have h₂ := frame_norm_le hn (hsub (stable_image hn (root_conj hu) (stable_conj hn hu h) g hy))
  have h₀ : (1-u)*g 0 = 0 := by
    apply unit_midpoint (crown_unit hn norm_one hy')
    · rwa [show u*x + (1-u)*g 0 = g 0 + u*(x - g 0) by ring]
    · rw [show u*x - (1-u)*g 0 = u*(g 0 + conj u*(u*x - g 0)) by
             rw [mul_add,← mul_assoc u (conj u),unit_prod huh]
             ring,norm_mul,huh,one_mul]
      exact h₂
  exact (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

end FiveCorners

namespace Dissection
open FiveCorners

variable {n k : ℕ} {u v : ℂ}

/-- A nontrivial rotational stabilizer of a part, of order exceeding
the number of parts, forces all placements to share the centre. -/
theorem center_of_stabilizer (D : Dissection n k) (hn : 0 < n) (i : Fin k)
    (hu : u ∈ crown n 1) (hl : k < orderOf u) (h : MapsTo (u * ·) (D.part i) (D.part i)) :
    ∀ j, D.f j ((D.f i).symm 0) = 0 := by
  have hvertex (a : Fin (k+1)) := root_power hu a.val
  choose owner ho using fun a => D.covered (subset_convexHull ℝ _ (hvertex a))
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt owner (by simp)
  let x := u^a.val
  let y := u^b.val
  let r := y*conj x
  have hx : x ∈ crown n 1 := hvertex a
  have hy : y ∈ crown n 1 := hvertex b
  have hr : r ∈ crown n 1 := crown_mul hy (root_conj hx)
  have hrx : r*x = y := by
    rw [show r = y*conj x from rfl,mul_assoc,mul_comm (conj x),unit_prod (crown_unit hn norm_one hx),mul_one]
  have hr' : r ≠ 1 := by
    intro heq
    rw [heq,one_mul] at hrx
    exact hab (Fin.ext ((IsPrimitiveRoot.orderOf u).pow_inj (by omega : a.val < orderOf u)
      (by omega : b.val < orderOf u) hrx))
  have hs : MapsTo (r * ·) (D.part i) (D.part i) := by
    intro z hz
    change y*conj x*z ∈ D.part i
    rw [mul_assoc]
    exact stable_power h b.val (stable_conj hn hx (stable_power h a.val) hz)
  have h₁ : x ∈ D.rel i (owner a) '' D.part i := by rw [D.rel_part]; exact ho a
  have h₂ : r*x ∈ D.rel i (owner a) '' D.part i := by rw [D.rel_part,he,hrx]; exact ho b
  have hc := stable_center hn hr hr' hs (D.rel i (owner a)) (by rw [D.rel_part]; exact D.sub _)
    h₁ h₂ (by rwa [hrx])
  obtain ⟨z,hz,hzx⟩ := h₁
  have hz' : z ∈ crown n 1 := by
    apply unit_crown hn (D.sub i hz)
    rw [← dist_zero_right,← (D.rel i (owner a)).dist_eq,hzx,hc,dist_zero_right]
    exact crown_unit hn norm_one hx
  exact D.center_of_contacts hn i (stable_average hn hr hr' hs hz hz')

theorem dvd_of_stabilizer (D : Dissection n k) (hn : 0 < n) (i : Fin k)
    (hu : u ∈ crown n 1) (hl : k < orderOf u) (h : MapsTo (u * ·) (D.part i) (D.part i)) :
    k ∣ 2*n :=
  D.center_dvd hn (D.center_of_stabilizer hn i hu hl h)

/-- Every mother rotation preserving a part is trivial when n is
coprime to 30. This does not require that the part contains a vertex. -/
theorem five_stabilizer (D : Dissection n 5) (hn : 0 < n) (hcop : Nat.Coprime n 30)
    (i : Fin 5) (hu : u ∈ crown n 1) (h : MapsTo (u * ·) (D.part i) (D.part i)) : u = 1 := by
  have hdiv := orderOf_dvd_of_pow_eq_one (show u^n = 1 from Eq.trans hu (one_pow n))
  have hcop' := Nat.Coprime.of_dvd_left hdiv hcop
  by_cases hl : 5 < orderOf u
  · have hd := D.dvd_of_stabilizer hn i hu hl h
    have hd' : 5 ∣ n := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 2) hd
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5) hd' (by decide) hcop)
  · apply orderOf_eq_one_iff.mp
    have hp : 0 < orderOf u := Nat.pos_of_dvd_of_pos hdiv hn
    have hd : orderOf u ∣ 60 := by interval_cases orderOf u <;> decide
    exact (hcop'.mul_right (hcop'.coprime_dvd_right (by decide : 2 ∣ 30))).eq_one_of_dvd hd

/-- The mirror is unique for any given pair of sets in a five-dissection. -/
theorem five_mirror_unique (D : Dissection n 5) (hn : 0 < n) (hcop : Nat.Coprime n 30)
    (i j : Fin 5) (hu : u ∈ crown n 1) (hv : v ∈ crown n 1)
    (h : (fun z => u*conj z) '' D.part i = D.part j)
    (h' : (fun z => v*conj z) '' D.part i = D.part j) : u = v := by
  have hs : MapsTo (u*conj v * ·) (D.part i) (D.part i) := by
    intro z hz
    have hy : v*conj z ∈ D.part j := h'.subset (mem_image_of_mem _ hz)
    obtain ⟨w,hw,he⟩ := h.symm.subset hy
    have he' := congrArg (fun y => u*conj y) he
    simp only [map_mul,conj_conj,← mul_assoc,unit_prod (crown_unit hn norm_one hu),one_mul] at he'
    rw [he'] at hw
    exact hw
  have he := D.five_stabilizer hn hcop i (crown_mul hu (root_conj hv)) hs
  apply mul_right_cancel₀ (crown_ne (root_conj hv) hn one_ne_zero)
  rw [he,unit_prod (crown_unit hn norm_one hv)]

end Dissection
end Poly
