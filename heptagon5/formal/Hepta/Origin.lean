module
public import Hepta.Constraints

@[expose] public section
noncomputable section
namespace Hepta
open Set Complex Function
open scoped ComplexConjugate

def Placement.atPt (g : Placement) (z : ℂ) :=
  g.t + g.u * (if g.rev then conj z else z)

theorem Placement.image_eq (g : Placement) (Q : Set ℂ) : g.image Q = g.atPt '' Q := by
  rcases g with ⟨_|_,x,t⟩ <;> simp only [Placement.image,shift,turn,reflect,flip,image_image,Bool.false_eq_true,ite_true,ite_false] <;> rfl

theorem Layout.exact_form (L : Layout 7) :
    ∃ g : Fin 5 → Placement, L.realizes g ∧ ∀ i z, (g i).atPt z = L.f i z := by
  choose u b H using (fun i => iso_form (L.f i))
  let g := fun i => Placement.mk (b i) (u i) (L.f i 0)
  have he (i z) : (g i).atPt z = L.f i z := (H i z).symm
  refine ⟨g,?_,he⟩
  intro i
  rw [Placement.image_eq,funext (he i)]
  rfl

theorem vect_add (v : View) (x y : ℂ) : vect v (x+y) = vect v x + vect v y := by
  rcases v with ⟨_|_,u⟩ <;> simp [vect,mul_add]

theorem vect_sub (v : View) (x y : ℂ) : vect v (x-y) = vect v x - vect v y := by
  rcases v with ⟨_|_,u⟩ <;> simp [vect,mul_sub]

@[simp] theorem vect_zero (v : View) : vect v 0 = 0 := by simp [vect]

theorem Placement.step (g : Placement) (v : View) (d : ℂ) :
    vect v (g.atPt d) = g.vec v + vect (g.perm v) d := by
  rw [Placement.atPt,vect_add]
  rcases g with ⟨_|_,x,t⟩ <;> rcases v with ⟨_|_,y⟩ <;>
    simp [Placement.perm,Placement.vec,follow,vect,Equiv.prodShear,← inv_eq_conj (Circle.norm_coe x),mul_assoc]

namespace ModFive
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def amplitudes (m : ℕ) (p : ℂ →+ ℂ) (c : ℂ) (v : View) : R :=
  if band m v then Y (-p (vect v c)) else 0

variable {g : Fin 5 → Placement} {m : ℕ} {p : ℂ →+ ℂ} {c d : ℂ}

theorem active_amp (m : ℕ) (p : ℂ →+ ℂ) (c : ℂ) :
    test p (amplitudes m p c) plus ≠ 0 := by
  apply active p m
  intro v
  unfold amplitudes
  split <;> simp

theorem perm_band {a : Placement} (h : a.u ^ m = 1) (v) :
    band m (a.perm v) ↔ band m v := by
  have he : (a.u:ℂ) ^ m = 1 := by rw [← Circle.coe_pow,h,Circle.coe_one]
  rcases v with ⟨_|_,x⟩ <;> rcases a with ⟨_|_,u,t⟩ <;>
    simp only at he <;>
    simp [band, Placement.perm, follow, Equiv.prodShear, mul_pow, Circle.coe_inv, inv_pow, he]

theorem fits_amp (hu : ∀ i, (g i).u ^ m = 1)
    (ht : ∀ i v, band m v → p (vect v ((g i).atPt d - c)) = 0) :
    Fits g p (amplitudes m p c) (amplitudes m p d) := by
  intro i v
  simp only [amplitudes,perm_band (hu i)]
  split_ifs with h
  · have e := ht i v h
    rw [vect_sub,Placement.step,map_sub,map_add] at e
    rw [Y_mul]
    congr 1
    linear_combination e
  · rw [zero_mul]

end ModFive
namespace Layout
open ModFive

variable (L : Layout 7) {g : Fin 5 → Placement}

/-- A common image of any one point under all five placements is impossible.
This works even when the group of their linear parts is infinite. -/
theorem no_common_image (hg : L.realizes g) (c d : ℂ) :
    ¬∀ i, (g i).atPt d = c := by
  intro h
  have ht (i : Fin 5) (v : View) (_ : band 0 v) :
      (AddMonoidHom.id ℂ) (vect v ((g i).atPt d - c)) = 0 := by simp [h i]
  have hc := collision hg (fits_amp (fun _ => pow_zero _) ht) (active_amp _ _ _)
  have hr := root_primitive (by decide : 0 < 7)
  simp only [AddMonoidHom.id_apply] at hc
  rcases hc with e|e|e
  · exact hr.ne_one (by decide) e
  · exact hr.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide) e
  · have h2 := hr.pow_inj (i := 2) (j := 1) (by decide) (by decide) (by simpa using e)
    omega

theorem displace (d : ℂ) : ∃ i j, L.f i d ≠ L.f j d := by
  obtain ⟨g,hg,he⟩ := L.exact_form
  by_contra! hn
  exact L.no_common_image hg (L.f 0 d) d (fun i => (he i d).trans (hn i 0))

end Layout
end Hepta
