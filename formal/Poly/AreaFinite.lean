module

public import Poly.AreaAverage

@[expose] public section

/-! The finite-angle necessary condition with arbitrary translations.
The group can be the actual generated group or a certified overgroup. -/

noncomputable section
namespace Poly.Area
open Hepta Set Complex Diam
open scoped ComplexConjugate

variable {R : RingC} {M n k s : ℕ} {D : Dissection n k} {G : Subgroup Iso}

namespace Places
variable (H : Places D G) [Finite G]

include H in
theorem scaled_ring (hn : 5 ≤ n) (hne : n ≠ 6) (ho : Odd s) (hd : s ∣ rotationOrder G)
    (hc : ConjClosed R) (hr : root n ∈ R) (hs : root s ∈ R)
    (hu : ∀ g ∈ G, (M:ℂ)*g 1 ∈ R)
    (ht : ∀ g ∈ G, ∀ i, (M:ℂ)*g (D.f i 0) ∈ R) :
    (M:ℂ)^2 * (((Nat.card G:ℂ)*n)/(s*k:ℂ)) ∈ R := by
  let : Fintype G := Fintype.ofFinite _
  let L := scaled M R ho hs
  have hv (g : Iso) (hg : g ∈ G) : crown n (g 1) ⊆ L.P := by
    rw [crown_eq_image n (centered_unit (H.center g hg))]
    rintro _ ⟨u,hu',rfl⟩
    have hum := root_mem_of_dvd (by omega) hr (dvd_refl n)
      ((show u^n = 1^n from hu').trans (one_pow _))
    change (M:ℂ)*(u*g 1) ∈ R
    rw [mul_left_comm]
    exact R.mul_mem hum (hu g hg)
  have hdir : root n - 1 ≠ 0 :=
    sub_ne_zero.mpr ((root_primitive (by omega : 0 < n)).ne_one (by omega))
  have hv := (orbit G D.shape).area_mem L ho (orbit_symmetric D.shape hd)
    (H.reduced L hn hv ht) hdir
  rw [H.area_eq hn ho] at hv
  have h := L.rational ho hs hc (M := M) (fun _ hz => hz) hn hne hr
    (a := Nat.card G * n) (Nat.mul_pos ho.pos (copies_pos D)) (by push_cast; exact hv)
  push_cast at h
  exact h

include H in
theorem ring (hn : 5 ≤ n) (hne : n ≠ 6) (ho : Odd s) (hd : s ∣ rotationOrder G)
    (hc : ConjClosed R) (hr : root n ∈ R) (hs : root s ∈ R)
    (hu : ∀ g ∈ G, g 1 ∈ R) (ht : ∀ i, D.f i 0 ∈ R) :
    ((Nat.card G:ℂ)*n)/(s*k:ℂ) ∈ R := by
  simpa using H.scaled_ring (M := 1) hn hne ho hd hc hr hs (by simpa using hu)
    (fun g hg i => by simpa using centered_mem hc (H.center g hg) (hu g hg) (ht i))

include H in
theorem scaled_dvd (hn : 5 ≤ n) (hne : n ≠ 6) (ho : Odd s) (hd : s ∣ rotationOrder G)
    (hu : ∀ g ∈ G, IsIntegral ℤ ((M:ℂ)*g 1))
    (ht : ∀ g ∈ G, ∀ i, IsIntegral ℤ ((M:ℂ)*g (D.f i 0))) :
    k ∣ M^2*(Nat.card G / s)*n := by
  have he := H.scaled_ring (R := integralClosure ℤ ℂ) (M := M) hn hne ho hd
    (fun _ hx => intg_conj hx)
    ((root_primitive (by omega : 0 < n)).isIntegral (by omega))
    ((root_primitive ho.pos).isIntegral ho.pos) hu ht
  have hs := hd.trans (rotation_dvd G)
  rw [mem_integralClosure_iff] at he
  apply Denom.divides_of_integral (copies_pos D)
  have hv : (s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  convert he using 1
  have hc : (s:ℂ)*↑(Nat.card G / s) = Nat.card G := by exact_mod_cast Nat.mul_div_cancel' hs
  push_cast
  rw [← hc]
  field_simp

include H in
theorem dvd (hn : 5 ≤ n) (hne : n ≠ 6) (ho : Odd s) (hd : s ∣ rotationOrder G)
    (hu : ∀ g ∈ G, IsIntegral ℤ (g 1)) (ht : ∀ i, IsIntegral ℤ (D.f i 0)) :
    k ∣ (Nat.card G / s)*n := by
  have hc : ConjClosed (integralClosure ℤ ℂ) := fun _ hx => intg_conj hx
  have he := H.scaled_dvd (M := 1) hn hne ho hd (by simpa using hu)
    (fun g hg i => by simpa [mem_integralClosure_iff] using centered_mem hc (H.center g hg) (hu g hg) (ht i))
  simpa using he

end Places

theorem ring_of_angles (D : Dissection n k) [Finite (angles D)] (hn : 5 ≤ n)
    (hne : n ≠ 6) (ho : Odd s) (hd : s ∣ rotationOrder (angles D))
    (hc : ConjClosed R) (hr : root n ∈ R) (hs : root s ∈ R)
    (hu : ∀ i, linear (D.f i) 1 ∈ R) (ht : ∀ i, D.f i 0 ∈ R) :
    ((Nat.card (angles D):ℂ)*n)/(s*k:ℂ) ∈ R :=
  (places_angles D).ring hn hne ho hd hc hr hs (angles_mem D hc hu) ht

theorem dvd_of_angles (D : Dissection n k) [Finite (angles D)] (hn : 5 ≤ n)
    (hne : n ≠ 6) (ho : Odd s) (hd : s ∣ rotationOrder (angles D))
    (hu : ∀ i, IsIntegral ℤ (linear (D.f i) 1)) (ht : ∀ i, IsIntegral ℤ (D.f i 0)) :
    k ∣ (Nat.card (angles D) / s)*n :=
  (places_angles D).dvd hn hne ho hd
    (angles_mem D (R := integralClosure ℤ ℂ) (fun _ hx => intg_conj hx) hu) ht

end Poly.Area
