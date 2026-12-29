module
public import Hepta.MixApart

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem ratio_seven (hh : 9<M.h) {r : Circle} (hr : r^M.h=1) : ((M.u:ℂ)/r)^7≠1 := by
  intro h
  apply ((M.outer_order hh (one_pow _)).2 r hr).1
  rw [← Circle.coe_div,← Circle.coe_pow,← Circle.coe_one,Circle.coe_inj,div_pow,div_eq_one] at h
  exact h

theorem in_flip {x : ℂ} (hx : x∈Hepta.frame 7 1) : conj x∈Hepta.frame 7 1 := by
  rw [← flip_frame]
  exact ⟨_,hx,rfl⟩

theorem left_norm (hh : 9<M.h) {p A : ℂ} (hp : p^7=1) (hA : A^7=1)
    (hf : M.Full p) (ha : A∈M.L.part 0) :
    ((M.u:ℂ)/M.a*p/A).re≤(Mix.ρ^6).re := by
  obtain ⟨z,hz,rfl⟩ := ha
  apply Mix.apart M.L hp hA (by rw [norm_div,Circle.norm_coe,Circle.norm_coe,div_one])
    (M.ratio_seven hh M.roots.1) (M.along 2 hz)
  intro w
  have he : w.piece (sample M.atRoot M.a⁻¹ false) := by
    simpa [q,present] using (hf w).1
  filter_upwards [he] with v hv
  have ht := M.along 0 hv
  rw [M.single,sample_apply,swapConj_false,M.atRoot_apply,Circle.coe_inv] at ht
  rw [M.single,M.left]
  convert ht using 1
  have := Circle.coe_ne_zero M.a
  field_simp
  ring

theorem right_norm (hh : 9<M.h) {p A : ℂ} (hp : p^7=1) (hA : A^7=1)
    (hf : M.Full p) (ha : A∈M.L.part 0) :
    ((M.u:ℂ)/M.b*conj p/A).re≤(Mix.ρ^6).re := by
  obtain ⟨z,hz,rfl⟩ := ha
  rw [← conj_re ((M.u:ℂ)/M.b*conj p/_),map_div₀,map_mul,conj_conj]
  apply Mix.apart M.L hp (by rw [←map_pow,hA,map_one])
    (by rw [norm_conj,norm_div,Circle.norm_coe,Circle.norm_coe,div_one])
    (by rw [← map_pow,ne_eq,map_eq_one_iff _ (RingHom.injective _)];exact M.ratio_seven hh M.roots.2.1)
    (in_flip (M.along 3 hz))
  intro w
  filter_upwards [(M.q_neg w M.atRoot M.b).mp (hf w).2] with v hv
  have ht := in_flip (M.along 0 hv)
  rw [M.single,M.atRoot_apply,map_add,map_mul,conj_conj] at ht
  rw [M.single,M.right,map_div₀,map_add,map_mul,map_add,map_mul,conj_ofReal,
    ← inv_eq_conj (Circle.norm_coe M.b)]
  convert ht using 1
  have := Circle.coe_ne_zero M.b
  field_simp
  ring

end Hepta.Mirror.Hub

