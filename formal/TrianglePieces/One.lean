module

public import TrianglePieces.Sides
public import TrianglePieces.Zero

@[expose] public section

/-! The one-triangle critical case. If any copy is inscribed, every
off-circle apex would have an obtuse angle. Otherwise all blades use
the same apex and the equal projections force it to be the origin. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta
open scoped Real ComplexConjugate Classical
variable {n k t : ℕ} {x p q : ℂ}

private theorem score_re (_hn : 3 ≤ n) (x p : ℂ) :
    secScore n p x = ((x+x/root n)/p).re := by
  rw [secScore_apply,add_div,add_re,mul_comm p,div_mul_eq_div_div]

private theorem scores_two (hn : 3 ≤ n) (hx : x ≠ 0) (s : Finset ℂ)
    (hs : ∀ p ∈ s, p ∈ crown n 1) (he : ∀ p ∈ s, ∀ q ∈ s, secScore n p x = secScore n q x) :
    s.card ≤ 2 := by
  let y := x+x/root n
  have hy : y ≠ 0 := by
    intro h
    have hr := sec_root_ne n
    have hh : x*(root n+1) = 0 := by
      unfold y at h
      field_simp at h
      linear_combination h
    have hi := congrArg im ((mul_eq_zero.mp hh).resolve_left hx)
    simp only [add_im,one_im,add_zero,zero_im] at hi
    exact (sec_root_im_pos hn).ne' hi
  let f := fun p : ℂ => decide (0 ≤ (y/p).im)
  have hinj : InjOn f ↑s := by
    intro p hp q hq hf
    have hr : (y/p).re = (y/q).re := by
      simpa only [score_re hn] using he p hp q hq
    have hh : normSq (y/p) = normSq (y/q) := by
      rw [← Complex.sq_norm,← Complex.sq_norm,norm_div,norm_div,
        crown_unit (by omega) norm_one (hs p hp),crown_unit (by omega) norm_one (hs q hq)]
    rw [normSq_apply,normSq_apply,hr,add_right_inj] at hh
    have hi : (y/p).im = (y/q).im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using hh :
          (y/p).im^2 = (y/q).im^2) with h|h
      · exact h
      have e : 0 ≤ (y/p).im ↔ 0 ≤ (y/q).im := by simpa [f] using hf
      by_cases h' : 0 ≤ (y/p).im
      · linarith [e.mp h']
      linarith [mt e.mpr h']
    have h := Complex.ext hr hi
    rw [div_eq_mul_inv,div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ hy h)
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) f (fun _ _ => Finset.mem_univ _) hinj

theorem fan_impossible (hn : 4 ≤ n) (A : Diagram n k 1) (he : k*1 = n-1)
    (hx : x ∉ verts n) (hz : x ∈ frame n 1) (ha : ∀ i, x ∈ (A.placed i 0).pts) : False := by
  have hn' : 3 ≤ n := by omega
  have hp : 0 < n := by omega
  have hs := strict_many hn' hz hx
  have hv {p} (h : p ∈ strictSides n x) : p ∈ crown n 1 :=
    (mem_verts hp).mp (Finset.mem_filter.mp h).1
  by_cases hx' : x ≠ 0
  · have hcard := scores_two hn' hx' (strictSides n x) (fun _ h => hv h) (by
      intro p h q h'
      obtain ⟨_,_,e⟩ := strict_owner hn' A he hx ha h
      obtain ⟨_,_,e'⟩ := strict_owner hn' A he hx ha h'
      rw [side_energy hp (hv h)] at e
      rw [side_energy hp (hv h')] at e'
      linarith)
    omega
  have hzero := not_not.mp hx'
  subst x
  have hall (p) (h : p ∈ verts n) : p ∈ strictSides n 0 :=
    Finset.mem_filter.mpr ⟨h,by rw [map_zero]; linarith [(sec_root_re_bounds hn').1]⟩
  choose f hf using fun p : ↥(verts n) => strict_owner hn' A he hx ha (hall p.val p.property)
  have hi : Function.Injective f := by
    intro p q hpq
    have he' := (hf p).1
    rw [hpq,(hf q).1] at he'
    have h₁ := (mem_verts hp).mp p.property
    have h₂ := crown_ne h₁ hp one_ne_zero
    have h₃ := crown_ne (next_mem h₁ hp) hp one_ne_zero
    have h₄ : p.val ∈ ({0,q.val,q.val*root n} : Finset ℂ) := he'.symm ▸
      (show p.val ∈ ({0,p.val,p.val*root n} : Finset ℂ) by simp)
    have h₅ : p.val*root n ∈ ({0,q.val,q.val*root n} : Finset ℂ) := he'.symm ▸
      (show p.val*root n ∈ ({0,p.val,p.val*root n} : Finset ℂ) by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton,h₂,h₃,false_or] at h₄ h₅
    exact Subtype.ext (same_pair hn' h₁ h₄ h₅)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,verts_card hp,Fintype.card_fin] at hc
  omega

namespace Diagram
variable (A : Diagram n k 1) {u : ℂ} {i j : Fin k}

theorem single_V : A.V = (A.T 0).pts := by simp [V,Finset.univ_unique]
theorem single_mass (u : ℂ) : A.base u = (A.T 0).mass u := by simp [base]

theorem single_wide (hn : 3 ≤ n) (he : k*1 = n-1)
    (hi : ∀ v ∈ A.V, A.D.f i v ∈ verts n) (hu : u ∈ A.V) (hj : A.D.f j u ∉ verts n) :
    π/2 < A.base u := by
  have hp : 0 < n := by omega
  have hs : (A.V.erase u).card = 2 := by
    have h := Finset.card_erase_add_one hu
    rw [A.single_V] at h ⊢
    rw [Tri.card] at h
    omega
  obtain ⟨p,q,hpq,h⟩ := Finset.card_eq_two.mp hs
  obtain ⟨hpu,hp'⟩ := Finset.mem_erase.mp (show p ∈ A.V.erase u by rw [h]; simp)
  obtain ⟨hqu,hq'⟩ := Finset.mem_erase.mp (show q ∈ A.V.erase u by rw [h]; simp)
  have hgood {v} (hv : v ∈ A.V) (hne : v ≠ u) : A.D.f j v ∈ verts n :=
    by_contra fun h => hne ((A.D.f j).injective (A.one_extra hn he hv hu h hj))
  have hc : A.center j ≠ A.center i := by
    intro hh
    have hh' := A.inside hp hu hj
    rw [hh,A.on_circle hp (hi _ hu)] at hh'
    exact lt_irrefl _ hh'
  have ha : Arc (A.center j) (A.center i) p q u :=
    ⟨hc,hpq,A.on_circle hp (hgood hp' hpu),A.on_circle hp (hi _ hp'),
      A.on_circle hp (hgood hq' hqu),A.on_circle hp (hi _ hq'),A.inside hp hu hj,
      A.on_circle hp (hi _ hu)⟩
  rw [A.single_V] at hu hp' hq'
  rw [single_mass,Tri.mass_at _ hu hp' hq' hpu.symm hqu.symm hpq]
  exact ha.wide

include A in
theorem no_one (hn : 4 ≤ n) (hd : ¬ k ∣ 2*n) (he : k*1 = n-1) : False := by
  have hn' : 3 ≤ n := by omega
  have ho : ∃ i, ∃ v ∈ A.V, A.D.f i v ∉ verts n := by
    by_contra! h
    obtain ⟨i,j,hij⟩ := A.distinct hn' hd
    have hs : A.V ⊆ A.shared i j :=
      fun v hv => Finset.mem_filter.mpr ⟨hv,h i v hv,h j v hv⟩
    have hl := (Finset.card_le_card hs).trans (A.shared_card (by omega) hij)
    rw [A.single_V,Tri.card] at hl
    omega
  obtain ⟨i,u,hu,hx⟩ := ho
  by_cases all : ∃ m, ∀ v ∈ A.V, A.D.f m v ∈ verts n
  · obtain ⟨m,hm⟩ := all
    have wide := A.single_wide hn' he hm hu hx
    have hh : π ≤ A.full (A.D.f i u) := by
      have h := A.off_le hn' i hu hx
      rwa [diff,demand,ite_eq_right hx,sub_zero] at h
    have hmiss : ∃ j, ∃ w ∈ A.V, A.D.f j w ∉ verts n ∧ i ≠ j := by
      by_contra! h
      unfold full at hh
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),A.cost_move,A.single_mass] at hh
      · exact ((A.T 0).mass_bounds (A.single_V ▸ hu)).2.not_ge hh
      intro j hji hj
      simp only [cost,Fin.sum_univ_one]
      apply Tri.mass_zero
      rw [placed,Tri.move_pts]
      intro h'
      obtain ⟨w,hw,he'⟩ := Finset.mem_image.mp h'
      exact hj (h j w (A.subV _ hw) (by rwa [he'])).symm
    obtain ⟨j,w,hw,hw',hij⟩ := hmiss
    linarith [A.single_wide hn' he hm hw hw',A.two_cost hn' he hij hu hw hx hw']
  apply fan_impossible hn A he hx (A.in_frame i hu)
  intro j
  push Not at all
  obtain ⟨w,hw,hw'⟩ := all j
  rw [placed,Tri.move_pts,A.one_extra hn' he hu hw hx hw']
  exact Finset.mem_image_of_mem _ (A.single_V ▸ hw)

end Diagram

theorem Diagram.sharp_lower (A : Diagram n k t) (hn : 3 ≤ n) (hk : 3 ≤ k) : n ≤ k*t := by
  have ht := (A.positive hn).2
  have hl := A.lower hn
  have h₀ : k*t ≠ n-2 := A.no_zero hn hk
  by_contra! h
  have he : k*t = n-1 := by omega
  have hd : ¬ k ∣ 2*n := by
    rintro ⟨j,hj⟩
    have hdiv : k ∣ 2 := by
      have h₁ : k ∣ 2*n := ⟨j,hj⟩
      have h₂ : k ∣ 2*(k*t) := dvd_mul_of_dvd_right (dvd_mul_right k _) 2
      have h₃ := Nat.dvd_sub h₁ h₂
      rwa [show 2*n-2*(k*t) = 2 by omega] at h₃
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hs := A.stronger hn hd
  rw [Nat.sub_mul,Nat.one_mul] at hs
  have hnk := Nat.mul_le_mul_left k ht
  have ht' : t = 1 ∨ t = 2 := by omega
  rcases ht' with rfl|rfl
  · exact A.no_one (by omega) hd he
  · exact A.no_two hn hd he

end Poly.Pieces
