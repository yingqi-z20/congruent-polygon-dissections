module

public import TrianglePieces.Two

@[expose] public section

/-! A fan with one common apex and congruent triangular blades cannot
have exactly n−1 blades. Every unsupported side requires its own blade,
and congruence gives the same projection of the apex on all those normals. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta
open scoped Real ComplexConjugate Classical

variable {n k : ℕ} {a b c x y p q : ℂ}

private theorem two_ends {P : Set ℂ} {L : ℂ →ₗ[ℝ] ℝ} {m : ℝ}
    (h : x ∈ convexHull ℝ P) (hl : ∀ z ∈ P, L z ≤ m) (hx : L x = m)
    (hs : ∀ z ∈ P, L z = m → z = p ∨ z = q) (hp : x ≠ p) (hq : x ≠ q) :
    p ∈ P ∧ L p = m ∧ q ∈ P ∧ L q = m := by
  have hh := cut_hull (f := -L) (b := -m) (fun z hz => neg_le_neg (hl z hz)) h
    (show (-L) x = -m by simp [hx])
  simp only [LinearMap.neg_apply,neg_inj] at hh
  have hs' : p ∈ P ∧ L p = m := by
    by_contra hn
    apply hq
    have ht : {z | z ∈ P ∧ L z = m} ⊆ {q} := by
      rintro z ⟨hz,he⟩
      exact (hs z hz he).resolve_left (by rintro rfl; exact hn ⟨hz,he⟩)
    simpa only [convexHull_singleton,mem_singleton_iff] using convexHull_mono ht hh
  refine ⟨hs'.1,hs'.2,?_⟩
  by_contra hn
  apply hp
  have ht : {z | z ∈ P ∧ L z = m} ⊆ {p} := by
    rintro z ⟨hz,he⟩
    exact (hs z hz he).resolve_right (by rintro rfl; exact hn ⟨hz,he⟩)
  simpa only [convexHull_singleton,mem_singleton_iff] using convexHull_mono ht hh

theorem side_ne (hn : 3 ≤ n) (hp : p ∈ crown n 1) : p ≠ p * root n := by
  intro he
  have hp' := crown_ne hp (by omega) one_ne_zero
  have hr : root n = 1 := mul_left_cancel₀ hp' (he.symm.trans (mul_one _).symm)
  have hi := sec_root_im_pos hn
  rw [hr,one_im] at hi
  exact (lt_irrefl _ hi)

theorem same_pair (hn : 3 ≤ n) (hp : p ∈ crown n 1)
    (h : p = q ∨ p = q*root n) (h' : p*root n = q ∨ p*root n = q*root n) : p = q := by
  have hc : 1+root n ≠ 0 := by
    intro he
    have := congrArg im he
    simp only [add_im,one_im,zero_im,zero_add] at this
    exact (sec_root_im_pos hn).ne' this
  apply mul_right_cancel₀ hc
  rw [mul_add,mul_add,mul_one,mul_one]
  rcases h with h|h
  · rw [h]
  rcases h' with h'|h'
  · rw [h',h,add_comm]
  exact (side_ne hn hp (h.trans h'.symm)).elim

def strictSides (n : ℕ) (x : ℂ) :=
  (verts n).filter fun p => secScore n p x < 1 + (root n).re

theorem strict_many (hn : 3 ≤ n) (hx : x ∈ frame n 1) (hx' : x ∉ verts n) :
    n-1 ≤ (strictSides n x).card := by
  let m := 1 + (root n).re
  have hn' : 0 < n := by omega
  let bad := (verts n).filter fun p => ¬ secScore n p x < m
  have hev {p} (hp : p ∈ bad) : p ∈ crown n 1 ∧ secScore n p x = m := by
    obtain ⟨hv,he⟩ := Finset.mem_filter.mp hp
    have h := (mem_verts hn').mp hv
    exact ⟨h,le_antisymm (secScore_bound hn h hx) (le_of_not_gt he)⟩
  have hbad : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,he⟩ := hev hp
    obtain ⟨hq,hf⟩ := hev hq
    let L := secScore n p + secScore n q
    have hb (z) (hz : z ∈ crown n 1) : L z ≤ m+m :=
      add_le_add (secScore_bound hn hp (subset_convexHull ℝ _ hz))
        (secScore_bound hn hq (subset_convexHull ℝ _ hz))
    have hr (z) (hz : z ∈ crown n 1) (hl : L z = m+m) : z = p ∨ z = p*root n := by
      by_contra! h
      exact (add_lt_add_of_lt_of_le (secScore_strict hn hp hz h.1 h.2)
        (secScore_bound hn hq (subset_convexHull ℝ _ hz))).ne hl
    have ho (z) (hz : z ∈ crown n 1) (hl : L z = m+m) : z = q ∨ z = q*root n := by
      by_contra! h
      exact (add_lt_add_of_le_of_lt (secScore_bound hn hp (subset_convexHull ℝ _ hz))
        (secScore_strict hn hq hz h.1 h.2)).ne hl
    have hh : x ∉ crown n 1 := mt (mem_verts hn').mpr hx'
    obtain ⟨h₁,h₂,h₃,h₄⟩ := two_ends hx hb (congrArg₂ (· + ·) he hf) hr
      (fun e => hh (e ▸ hp)) (fun e => hh (e ▸ next_mem hp hn'))
    exact same_pair hn hp (ho _ h₁ h₂) (ho _ h₃ h₄)
  have ht := Finset.card_filter_add_card_filter_not (s := verts n)
    (fun p => secScore n p x < m)
  change (strictSides n x).card + bad.card = (verts n).card at ht
  rw [verts_card hn'] at ht
  omega

/-- Squared side lengths, summed over the three unordered pairs. -/
def energy (a b c : ℂ) := dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2

theorem Tri.energy_at (T : Tri) (ha : a ∈ T.pts) (hb : b ∈ T.pts) (hc : c ∈ T.pts)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    energy a b c = energy T.a T.b T.c := by
  have h₁ := dist_comm T.a T.b
  have h₂ := dist_comm T.b T.c
  have h₃ := dist_comm T.c T.a
  simp only [Tri.pts,Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> first | contradiction | simp only [energy,h₁,h₂,h₃]
  all_goals ring

theorem side_energy (hn : 0 < n) (hp : p ∈ crown n 1) (x : ℂ) :
    energy x p (p*root n) =
    2*normSq x + 2 + ‖1-root n‖^2 - 2*secScore n p x := by
  have h₁ := crown_unit hn norm_one hp
  have h₂ := crown_unit hn norm_one (next_mem hp hn)
  have he : dist p (p*root n) = ‖1-root n‖ := by
    rw [dist_eq_norm,show p-p*root n = p*(1-root n) by ring,norm_mul,h₁,one_mul]
  rw [energy,he,dist_comm (p*root n) x,dist_eq_norm,dist_eq_norm,Complex.sq_norm,
    Complex.sq_norm (x-p*root n),normSq_sub,normSq_sub,← Complex.sq_norm p,
    ← Complex.sq_norm (p*root n),h₁,h₂,secScore_apply,div_eq_mul_inv,div_eq_mul_inv,
    inv_eq_conj h₁,inv_eq_conj h₂]
  ring

theorem strict_owner (hn : 3 ≤ n) (A : Diagram n k 1) (heq : k*1 = n-1) (hx : x ∉ verts n)
    (ha : ∀ i, x ∈ (A.placed i 0).pts) (hp : p ∈ strictSides n x) :
    ∃ i, (A.placed i 0).pts = {x,p,p*root n} ∧
      energy x p (p*root n) = energy (A.T 0).a (A.T 0).b (A.T 0).c := by
  have hn' : 0 < n := by omega
  have h₀ := (mem_verts hn').mp (Finset.mem_filter.mp hp).1
  have h₁ := next_mem h₀ hn'
  have hpq := side_ne hn h₀
  have hp' := crown_ne h₀ hn' one_ne_zero
  let q := p*root n
  let m := 1 + (root n).re
  let z := (1/2:ℝ) • p + (1/2:ℝ) • q
  have hz : z ∈ frame n 1 := (convex_convexHull ℝ (crown n 1))
    (subset_convexHull ℝ _ h₀) (subset_convexHull ℝ _ h₁) (by norm_num) (by norm_num) (by norm_num)
  have he : secScore n p z = m := by
    simp only [z,q,map_add,map_smul,secScore_left hp',secScore_right hp',smul_eq_mul,m]
    ring
  obtain ⟨⟨i,j⟩,hi⟩ := mem_iUnion.mp (A.all_tile.cover.symm ▸ hz :
    z ∈ ⋃ ij : Fin k × Fin 1, (A.placed ij.1 ij.2).body)
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  let T := A.placed i 0
  have hz' : z ∈ convexHull ℝ (T.pts : Set ℂ) := T.hull.symm ▸ hi
  have hs (y) (hy : y ∈ (T.pts : Set ℂ)) : y ∈ frame n 1 :=
    A.all_tile.sub (i,0) (T.mem hy)
  have hf (y) (hy : y ∈ (T.pts : Set ℂ)) (h' : secScore n p y = m) : y = p ∨ y = q := by
    have hy' : y ∈ verts n := by
      by_contra ho
      have ha' := ha i
      simp only [T,Diagram.placed,Tri.move_pts,Finset.mem_coe] at hy ha'
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha'
      have hwe := A.one_extra hn heq (A.subV _ hu) (A.subV _ hw) ho hx
      rw [hwe] at h'
      exact (Finset.mem_filter.mp hp).2.ne h'
    by_contra! h
    exact (secScore_strict hn h₀ ((mem_verts hn').mp hy') h.1 h.2).ne h'
  have hzp : z ≠ p := by
    intro hh
    apply hpq
    change p = q
    unfold z at hh
    simp only [real_smul,ofReal_div,ofReal_one,ofReal_ofNat] at hh
    linear_combination -2*hh
  have hzq : z ≠ q := by
    intro hh
    apply hpq
    change p = q
    unfold z at hh
    simp only [real_smul,ofReal_div,ofReal_one,ofReal_ofNat] at hh
    linear_combination 2*hh
  obtain ⟨h₂,_,h₃,_⟩ := two_ends hz' (fun y hy => secScore_bound hn h₀ (hs y hy)) he hf hzp hzq
  have hxp : x ≠ p := fun h => hx (h ▸ (Finset.mem_filter.mp hp).1)
  have hxq : x ≠ q := fun h => hx (h ▸ (mem_verts hn').mpr h₁)
  refine ⟨i,T.of_three (ha i) h₂ h₃ hxp hxq hpq,?_⟩
  rw [T.energy_at (ha i) h₂ h₃ hxp hxq hpq]
  simp only [T,Diagram.placed,Tri.move,energy,IsometryEquiv.dist_eq]

end Poly.Pieces
