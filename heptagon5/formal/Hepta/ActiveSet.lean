module
public import Hepta.Isolation

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

theorem live (hv : F.D.Strand u w y) (hn : u j ≠ 0) : F.D.Sing j :=
  (F.D.sing_base _).mpr (by_contra fun h => hn (hv.absent F.axis h))

theorem vanish (hv : F.D.Strand u w y) (he : u j false = 0) : u j = 0 := by
  by_contra hn
  have hb : (F.D.base j).b ≠ 0 := by rw [F.D.plain_panel];exact F.pivot (F.live hv hn)
  have hw := hv.resolved F.axis hb
  rw [Diagram.amplitude,he,zero_div,zero_smul] at hw
  exact hn hw

def active (i : Fin F.m) := ∃ u w y, F.D.Strand u w y ∧ F.focused u ∧ u i.val false ≠ 0

open scoped Classical in
def lit (s : ℕ) := (F.tile s).filter F.active

theorem lit_iff {i : Fin F.m} : i ∈ F.lit s ↔ i.val%F.h=s ∧ F.active i := by
  classical
  simp [lit,tile]

theorem lifted (hh : 6 < F.h) (hs : F.D.agrees s) (i : Fin F.m) (hi : i ∈ F.lit s) :
    ∃ v, v ≠ 0 ∧ F.pencil s 1 (conj (F.point (i.val-s))) v = 0 := by
  obtain ⟨he,u,w,y,hv,hc,hu⟩ := F.lit_iff.mp hi
  have h : i.val = s + F.h * (i.val/F.h) := by rw [← he,Nat.mod_add_div]
  have ht : i.val-s = F.h*(i.val/F.h) := by omega
  rw [h] at hu
  rw [ht]
  exact F.isolated hh hs (dvd_mul_right ..) hv hc hu

def Full (s : ℕ) := ∀ z, ∃ v, v≠0 ∧ F.Law s z v

theorem lit_size (hh : 6 < F.h) (hs : F.D.agrees s) (hn : ¬F.Full s) :
    (F.lit s).card ≤ 6 := by
  classical
  unfold Full at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  have hinj : Function.Injective (F.pencil s 1 a) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact by_contra fun h => ha x h ((F.law_iff ..).mp hx)
  let z (i : ↥(F.lit s)) := conj (F.point (i.val.val-s))
  have prop (i : ↥(F.lit s)) :
      F.h ∣ i.val.val-s ∧ i.val.val-s<F.m ∧ s ≤ i.val.val := by
    have h := (F.lit_iff.mp i.property).1
    have he := Nat.mod_add_div i.val.val F.h
    rw [h] at he
    have := i.val.isLt
    exact ⟨⟨i.val.val/F.h,by omega⟩,by omega,by omega⟩
  have hz : Function.Injective z := by
    intro i j e
    obtain ⟨hi,hi',hi''⟩ := prop i
    obtain ⟨hj,hj',hj''⟩ := prop j
    have he := F.point_unique hi hj ((starRingEnd ℂ).injective e) hi' hj'
    exact Subtype.ext (Fin.ext (by omega))
  rw [← Fintype.card_coe,← Pencil.six]
  exact Pencil.pencils (F.pencil s 1) (F.pencil s 0 1) (F.linear s) a hinj z hz
    (fun i => F.lifted hh hs _ i.property)

end Hepta.Mirror.Frame

