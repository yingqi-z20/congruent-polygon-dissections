module
public import Hepta.ThreeForm

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}


/-- Two positive placements around the middle direction, in either order. -/
structure Triple where
  x : Fin 3
  y : Fin 3
  z : Fin 3
  first : (F.P x).rev=false
  second : (F.P y).rev=false
  cover : ∀ i, i=x ∨ i=y ∨ i=z
  angle : (F.u x:ℂ)+F.u y=F.u z

theorem outer_angle {X Y Z : Circle} (hs : (X:ℂ)^2+(Y:ℂ)^2+(Z:ℂ)^2=0)
    (hx : (X:ℂ)^3= -(Z:ℂ)^3) (hy : (Y:ℂ)^3= -(Z:ℂ)^3) : (X:ℂ)+Y=Z := by
  have hn : X≠Y := by
    intro hh
    have he : ((X^2:Circle):ℂ) + ↑(Y^2:Circle) + ↑(Z^2:Circle)=0 := by
      simp only [Circle.coe_pow,hs]
    exact (by decide : ¬3∣1) (triangle_three he (by rw [hh]))
  have hf : (X:ℂ)^2 + X*Y + (Y:ℂ)^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (fun h : (X:ℂ) = Y => hn (Circle.ext h)))
    linear_combination hx-hy
  have hxy : (X:ℂ)*Y-(Z:ℂ)^2=0 := by linear_combination hf-hs
  apply mul_right_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero Z))
  linear_combination (X:ℂ)*hf - hx - ((X:ℂ)+Y)*hxy

theorem outer_triple (hh : F.h=6) (hs : F.straight) : Nonempty (Triple F) := by
  have hc : F.D.agrees 2 := by
    simpa [r,d,hs.uniform,hh] using F.basic
  have he := F.eq_parts.mp hc
  rw [(F.straight_sum hs 2).1,(F.straight_sum hs 2).2] at he
  let a := fun i => (F.u i:ℂ)^3
  have h₀ (i) : a i=a 0 ∨ a i= -a 0 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simp only [a,← pow_mul,← Circle.coe_pow]
    rw [← F.flat.mp (dvd_of_eq hh) i]
  have hf (h₁ : a 1=a 0) (h₂ : a 2=a 0) : False := by
    have hu : F.h∣3 := F.flat.mpr (by
      intro i
      apply Circle.ext
      rw [Circle.coe_pow,Circle.coe_pow]
      fin_cases i
      · rfl
      · exact h₁.symm
      · exact h₂.symm)
    rw [hh] at hu
    exact (by decide : ¬6∣3) hu
  rcases h₀ 1 with h₁|h₁ <;> rcases h₀ 2 with h₂|h₂
  · exact (hf h₁ h₂).elim
  · exact ⟨0,1,2,hs _,hs _,by decide,outer_angle he
      (by change a 0= -a 2; rw [h₂,neg_neg]) (by change a 1= -a 2; rw [h₂,neg_neg,h₁])⟩
  · refine ⟨0,2,1,hs _,hs _,by decide,outer_angle ?_ ?_ ?_⟩
    · linear_combination he
    · change a 0= -a 1;rw [h₁,neg_neg]
    · change a 2= -a 1;rw [h₁,neg_neg,h₂]
  · exact ⟨1,2,0,hs _,hs _,by decide,outer_angle (by linear_combination he) h₁ h₂⟩

theorem choose_triple (hh : F.h=6) : ∃ G : Frame, G.h=6 ∧ Nonempty (Triple G) := by
  by_cases hu : F.unified
  · obtain ⟨G,hg,_,ht⟩ := F.direct_form hu
    exact ⟨G,ht.trans hh,G.outer_triple (ht.trans hh) hg⟩
  obtain ⟨p⟩ := F.side hu
  have hc : F.D.agrees 1 := by simpa [r,d,hu,hh] using F.basic
  have he := p.match_iff.mp hc
  simp only [pow_one] at he
  have hx := (p.split p.x).1.mpr (.inl rfl)
  have hy := (p.split p.y).1.mpr (.inr rfl)
  cases hb : p.b
  · exact ⟨F,hh,⟨p.x,p.y,p.z,hx.trans hb,hy.trans hb,p.cover,he⟩⟩
  refine ⟨F.exchange,F.exchange_h.trans hh,⟨p.x,p.y,p.z,?_,?_,p.cover,?_⟩⟩
  · rw [exchange_sign,hx,hb];rfl
  · rw [exchange_sign,hy,hb];rfl
  · simpa only [F.exchange_u,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),map_add] using
      congrArg conj he

end Hepta.Mirror.Frame

