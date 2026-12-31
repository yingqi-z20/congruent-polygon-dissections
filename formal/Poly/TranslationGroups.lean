module

public import Poly.TranslationTiling
public import Poly.AreaMotion
public import Poly.CommonBasic

@[expose] public section

/-! Summing rotated and reflected copies of the tiling. Each left orbit
H A of a linear part gives exactly |H| translation labels. -/

noncomputable section
namespace Poly.Translation
open Hepta Set Area
open scoped ComplexConjugate

variable {n k p : ℕ} {G : Subgroup Iso} {κ : Type*}

/-- The intersection of G with the symmetries of the outer frame. -/
def frameGroup (n : ℕ) (G : Subgroup Iso) : Subgroup G where
  carrier := {g | (g:Iso) '' frame n 1 = frame n 1}
  one_mem' := image_id _
  mul_mem' := by
    intro g h hg hh
    change (fun z => (g:Iso) ((h:Iso) z)) '' frame n 1 = _
    rw [← image_image,show (h:Iso) '' frame n 1 = frame n 1 from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change (g:Iso).symm '' frame n 1 = _
    conv => lhs; arg 2; rw [← show (g:Iso) '' frame n 1 = frame n 1 from hg]
    exact (g:Iso).toEquiv.symm_image_image _

private theorem frame_count (hn : 0 < n) (hc : ∀ g ∈ G, g 0 = 0) :
    mult (fun g : G => ((g:Iso) 1)^n) 1 = Nat.card (frameGroup n G) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun g => ?_))
  change ((g:Iso) 1)^n = 1 ↔ (g:Iso) '' frame n 1 = frame n 1
  have h0 := hc g g.property
  constructor
  · intro h
    rw [centered_frame h0]
    apply congrArg (convexHull ℝ)
    ext z
    change z^n = ((g:Iso) 1)^n ↔ z^n = 1^n
    rw [h,one_pow]
  intro h
  have h1 : (g:Iso) 1 ∈ frame n 1 := h ▸ mem_image_of_mem (g:Iso)
    (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  exact (show ((g:Iso) 1)^n = 1^n from unit_crown hn h1 (centered_unit h0)).trans (one_pow _)

/-- If a negative frame occurs, multiplication by one such element
identifies the positive and negative fibers, even for reflections. -/
private theorem opposite_count (n : ℕ) (hc : ∀ g ∈ G, g 0 = 0) :
    mult (fun g : G => ((g:Iso) 1)^n) ((-1:ℂ)^n) = 0 ∨
      mult (fun g : G => ((g:Iso) 1)^n) ((-1:ℂ)^n) =
        mult (fun g : G => ((g:Iso) 1)^n) 1 := by
  by_cases hex : ∃ r : G, ((r:Iso) 1)^n = (-1:ℂ)^n
  · right
    obtain ⟨r,hr⟩ := hex
    symm
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight r) (fun g => ?_))
    change ((g:Iso) 1)^n = 1 ↔ ((g:Iso) ((r:Iso) 1))^n = (-1:ℂ)^n
    have he : ((g:Iso) ((r:Iso) 1))^n = ((g:Iso) 1)^n * (-1:ℂ)^n := by
      rcases centered_form (hc g g.property) with h | h
      · rw [h ((r:Iso) 1),mul_pow,hr]
      · rw [h ((r:Iso) 1),mul_pow,← map_pow (starRingEnd ℂ),hr,
          map_pow (starRingEnd ℂ),map_neg,map_one (starRingEnd ℂ)]
    rw [he,mul_eq_right₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  left
  have : IsEmpty {g : G // ((g:Iso) 1)^n = (-1:ℂ)^n} :=
    ⟨fun g => hex ⟨g.val,g.property⟩⟩
  exact Nat.card_of_isEmpty

private theorem orbit_mult (f : Fin k → κ) (u : Fin k → G) (a : κ × G) :
    mult (fun w : G × Fin k => (f w.2,w.1 * u w.2)) a = mult f a.1 := by
  rcases a with ⟨b,h⟩
  refine Nat.card_congr
    ⟨fun w => ⟨w.val.2,congrArg Prod.fst w.property⟩,
     fun i => ⟨(h * (u i.val)⁻¹,i.val),by simp [i.property]⟩,?_,fun _ => rfl⟩
  rintro ⟨⟨g,i⟩,hw⟩
  have he : g * u i = h := congrArg Prod.snd hw
  apply Subtype.ext
  exact Prod.ext (by simp [← he]) rfl

theorem grouped (D : Dissection n k) (hn : 3 ≤ n) (hp : p.Prime)
    (G : Subgroup Iso) [Finite G] (hc : ∀ g ∈ G, g 0 = 0)
    (hs : ¬ p ∣ Nat.card (frameGroup n G))
    [Finite κ] (f : Fin k → κ) (B : κ → Iso)
    (hf : ∀ i, ∃ g : G, linear (D.f i) = (g:Iso) * B (f i))
    (hm : ∀ a, p ∣ mult f a) :
    bound n ≤ Nat.card κ * Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fintype κ := Fintype.ofFinite _
  choose u hu using hf
  let Q (a : κ × G) := ((a.2:Iso) * B a.1) '' D.P
  let t (w : G × Fin k) := (w.1:Iso) (D.f w.2 0)
  let F (w : G × Fin k) := (f w.2,w.1 * u w.2)
  let y (g : G) := phase g (hc _ g.property)
  have he (g : G) (i) : shift (t (g,i)) (Q (F (g,i))) = (g:Iso) '' D.part i := by
    unfold Q F t
    rw [shift,Dissection.part,image_image,image_image]
    apply image_congr
    intro z _
    change (g:Iso) (D.f i 0) + (((g:Iso) * (u i:Iso)) * B (f i)) z = (g:Iso) (D.f i z)
    rw [mul_assoc,← hu,IsometryEquiv.mul_apply,← centered_add (hc g g.property),← split_iso]
  have ht (g : G) : Tiling (frame n (y g)) (fun i => shift (t (g,i)) (Q (F (g,i)))) := by
    simp_rw [he]
    rw [show frame n (y g) = (g:Iso) '' frame n 1 from (centered_frame (hc g g.property) n).symm]
    exact D.tiling.image _
  have h := bound_of_views hn hp y F Q t (fun _ => D.shape.image _) ht
    (fun a => by rw [show mult F a = _ from orbit_mult f u a]; exact hm _)
    (by change ¬ p ∣ mult (fun g : G => ((g:Iso) 1)^n) 1
        rwa [frame_count (by omega) hc]) (opposite_count n hc)
  simpa only [Fintype.card_prod,Nat.card_eq_fintype_card] using h

/-- Group linear parts by the orbits G Aᵢ under left multiplication. -/
def cosetRel (D : Dissection n k) (G : Subgroup Iso) : Setoid (Fin k) where
  r i j := ∃ g : G, linear (D.f i) = (g:Iso) * linear (D.f j)
  iseqv := by
    constructor
    · intro i; exact ⟨1,(one_mul _).symm⟩
    · rintro i j ⟨g,hg⟩
      exact ⟨g⁻¹,by rw [hg]; exact (inv_mul_cancel_left _ _).symm⟩
    · rintro i j l ⟨g,hg⟩ ⟨h,hh⟩
      exact ⟨g*h,by rw [hg,hh]; exact (mul_assoc _ _ _).symm⟩

def cosetCount (D : Dissection n k) (G : Subgroup Iso) := Nat.card (Quotient (cosetRel D G))

/-- The finite-group refinement of the translation bound, with b the
actual number of occupied cosets and s = |G ∩ Dₙ|. -/
theorem cosets (D : Dissection n k) (hn : 3 ≤ n) (hp : p.Prime)
    (G : Subgroup Iso) [Finite G] (hc : ∀ g ∈ G, g 0 = 0)
    (hs : ¬ p ∣ Nat.card (frameGroup n G))
    (hm : ∀ i, p ∣ Nat.card {j // (cosetRel D G).r j i}) :
    bound n ≤ cosetCount D G * Nat.card G := by
  let f := Quotient.mk (cosetRel D G)
  apply grouped D hn hp G hc hs f (fun a => linear (D.f a.out))
  · intro i
    exact Quotient.exact (Quotient.out_eq (f i)).symm
  · intro a
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective a
    have he : mult f (f i) = Nat.card {j // (cosetRel D G).r j i} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ⟨Quotient.exact,Quotient.sound⟩))
    rw [show Quotient.mk _ i = f i from rfl,he]
    exact hm i

private def centered : Subgroup Iso where
  carrier := {g | g 0 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g (h 0) = 0
    rw [show h 0 = 0 from hh]
    exact hg
  inv_mem' := fun {_} h => centered_inv h

/-- A single coset of a cyclic group of order dividing 2 or 3 is too
small for six copies of a pentagon. No condition on the translations
or on the multiplicities of the separate directions is used. -/
theorem pentagon_cyclic (D : Dissection 5 6) (g B : Iso) (hg : g 0 = 0)
    (ho : g^2 = 1 ∨ g^3 = 1)
    (h : ∀ i, ∃ z : ℤ, linear (D.f i) = g^z * B) : False := by
  let H := Subgroup.zpowers g
  have hd : Nat.card H ∣ 2 ∨ Nat.card H ∣ 3 := by
    rw [show Nat.card H = orderOf g from Nat.card_zpowers _]
    exact ho.imp orderOf_dvd_of_pow_eq_one orderOf_dvd_of_pow_eq_one
  have hne : Nat.card H ≠ 0 := by
    intro hz
    rw [hz] at hd
    norm_num at hd
  have : Finite H := Nat.finite_of_card_ne_zero hne
  have hc : ∀ x ∈ H, x 0 = 0 := fun _ hx =>
    (show H ≤ centered from Subgroup.zpowers_le_of_mem hg) hx
  have hB (i) : ∃ r : H, linear (D.f i) = (r:Iso) * B := by
    obtain ⟨z,hz⟩ := h i
    exact ⟨⟨g^z,Subgroup.mem_zpowers_iff.mpr ⟨z,rfl⟩⟩,hz⟩
  obtain ⟨p,hp,h6,hnd⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ 6 ∧ ¬ p ∣ Nat.card H := by
    rcases hd with h₂|h₃
    · exact ⟨3,Nat.prime_three,by decide,fun e => (by decide : ¬ 3 ∣ 2) (e.trans h₂)⟩
    · exact ⟨2,Nat.prime_two,by decide,fun e => (by decide : ¬ 2 ∣ 3) (e.trans h₃)⟩
  have hs : ¬ p ∣ Nat.card (frameGroup 5 H) :=
    fun e => hnd (e.trans (frameGroup 5 H).card_subgroup_dvd_card)
  have hm (a : Unit) : p ∣ mult (fun _ : Fin 6 => ()) a := by
    cases a
    simpa [mult,Nat.card_eq_fintype_card,Fintype.card_subtype] using h6
  have hb := grouped D (by decide) hp H hc hs (fun _ => ()) (fun _ => B) hB hm
  rw [bound_five,Nat.card_unique,one_mul] at hb
  rcases hd with h₂|h₃
  · exact (Nat.le_of_dvd (by decide : 0 < 2) h₂).not_gt (by omega)
  · exact (Nat.le_of_dvd (by decide : 0 < 3) h₃).not_gt (by omega)

/-- In particular, two directions related by a fixed linear reflection
cannot occur alone, even with a 1:5 split. -/
theorem pentagon_involution (D : Dissection 5 6) (g B : Iso) (hg : g 0 = 0)
    (ho : g^2 = 1)
    (h : ∀ i, linear (D.f i) = B ∨ linear (D.f i) = g * B) : False := by
  apply pentagon_cyclic D g B hg (.inl ho)
  intro i
  rcases h i with e|e
  · exact ⟨0,by simpa only [zpow_zero,one_mul] using e⟩
  · exact ⟨1,by simpa only [zpow_one] using e⟩

end Poly.Translation
