module

public import Poly.TriSevenDisc

@[expose] public section

/-! Common offset forces a positive real shifted apex of length
strictly less than one, bounding the radius of the whole shifted tile. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex

def L (d : ℂ) := (1+d).re

namespace Single
variable {m : ℕ} {P : Set ℂ} {Q : Fin 4 → ℂ} {d z t : ℂ} (h : Single P Q d m)
include h

theorem real : (L d : ℂ) = 1+d := by
  apply Complex.ext
  · exact ofReal_re (L d)
  rw [ofReal_im]
  obtain ⟨t,ht,hh⟩ := mark_of_mem h.region (shifted d h.corner)
  symm
  refine projection_real omega_third (one_mem h.positive hh) (h.count _ ht) (h.first _ ht) ?_ ?_
  · intro g hg
    exact unit_of h.positive ((mem_cloud h.positive).mp hg).1
  · intro g hg
    exact cone omega_third h.core.sub (mark_mem h.region ((mem_cloud h.positive).mp hg).2)

theorem limits (hz : z ∈ shift d P) : -L d/2 ≤ B ω z ∧ -L d/2 ≤ C ω z := by
  have hb : B ω (1+d) = -L d/2 := by
    rw [← h.real,B,mul_comm,re_ofReal_mul,omega_third.real]
    ring
  have hc : C ω (1+d) = -L d/2 := by
    rw [← h.real,C,mul_comm,re_ofReal_mul,omega_third.square.real]
    ring
  have he := cone omega_third h.core.sub hz
  rwa [Cone,hb,hc] at he

theorem nonneg : 0 ≤ L d := by
  obtain ⟨x,hx,_,hx'⟩ := h.above (shifted d h.corner)
  obtain ⟨hb,hc⟩ := h.limits hx
  linarith [omega_third.total x]

theorem bound (hz : z ∈ shift d P) : normSq z ≤ L d^2 := by
  obtain ⟨x,hx,he,hx'⟩ := h.above hz
  obtain ⟨hb,hc⟩ := h.limits hx
  rw [← he]
  exact (disc omega_third (by linarith [h.nonneg]) hb hc).1

theorem upper (hz : z ∈ band P Q d) : normSq z ≤ L d^2 := by
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hz
  rw [rot_norm (h.unit i)]
  exact h.bound hx

theorem pos : 0 < L d := by
  by_contra! hn
  have he := h.nonneg.antisymm hn
  have hz : shift d P ⊆ {0} := by
    intro x hx
    have hh := h.bound hx
    rw [← he] at hh
    exact normSq_eq_zero.mp (by linarith [normSq_nonneg x])
  have hx := shifted d h.corner
  have hreg := h.region
  generalize shift d P = A at hz hx hreg
  obtain ⟨K,_,hc,rfl⟩ := hreg
  obtain ⟨Y,hY,_⟩ := mem_sUnion.mp hx
  have hh := (hc Y hY).body.thick.mono
    (interior_mono ((subset_sUnion_of_mem hY).trans hz))
  rw [interior_singleton] at hh
  exact not_nonempty_empty hh

theorem lt : L d < 1 := by
  classical
  have hn : normSq (1+d) = L d^2 := by rw [← h.real,normSq_ofReal,sq]
  have hz (i : Fin 4) := disc_T omega_third (h.inside i (shifted d h.corner))
  have he (i : Fin 4) : normSq (Q i*(1+d)) = L d^2 := (rot_norm (h.unit i) _).trans hn
  by_contra! hle
  have hh : L d^2 = 1 := by nlinarith [(hz 0).1,he 0]
  have hp : 1+d ≠ 0 := normSq_pos.mp (by rw [hn,hh]; exact one_pos)
  have hs : Finset.univ.image (fun i => Q i*(1+d)) ⊆ {1,ω,ω^2} := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact (hz i).2 ((he i).trans hh)
  have hc := (Finset.card_le_card hs).trans Finset.card_le_three
  rw [Finset.card_image_of_injective _ (fun _ _ e => h.injective (mul_right_cancel₀ hp e)),
    Finset.card_univ,Fintype.card_fin] at hc
  omega

end Single
end Poly.TriSeven
