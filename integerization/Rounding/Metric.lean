module

public import Rounding.MetricAtlas

@[expose] public section

/-! Finite temporary colours and source port numbers on any supplied atlas.
These existence constructions may choose arbitrary finite enumerations. -/

noncomputable section
namespace Rounding
open scoped Classical

variable {V E : Type} {G : Graph V E} {d B : ℕ}

namespace Atlas

namespace Label

def number {α : Type} (s : Finset α) (hs : s.card ≤ B) (x : α) (hx : x ∈ s) :
    Fin B := Fin.castLE hs (s.equivFin ⟨x,hx⟩)

theorem number_inj {α : Type} {s t : Finset α} {hs : s.card ≤ B} {ht : t.card ≤ B}
    {x y : α} {hx : x ∈ s} {hy : y ∈ t}
    (h : s = t) (he : number s hs x hx = number t ht y hy) : x = y := by
  subst t
  exact congrArg Subtype.val (s.equivFin.injective (Fin.castLE_injective hs he))

end Label

open Label
variable (A : Atlas G d B)

/-- Use the enumeration of the star of the source. Parallel edges retain
distinct port numbers, and loops also have a well-defined port. -/
def port (e : E) : Fin B :=
  number (A.star (G.src e)) (A.degree _) e ((A.mem_star ..).mpr (.inl rfl))

theorem port_inj (e f : E) (hs : G.src e = G.src f) (hp : A.port e = A.port f) :
    e = f :=
  number_inj (congrArg A.star hs) hp

namespace Label

def residue (m : ℕ) (a : ℤ) : Fin (m+1) :=
  let h : (0 : ℤ) < ↑(m+1 : ℕ) := by positivity
  ⟨(a % ↑(m+1 : ℕ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg a h.ne')).mpr (Int.emod_lt_of_pos a h)⟩

theorem residue_inj {m : ℕ} {a b : ℤ} (h : |a-b| ≤ (m:ℤ))
    (he : residue m a = residue m b) : a = b := by
  have hp : (0 : ℤ) < ↑(m+1 : ℕ) := by positivity
  have hv := congrArg (fun i : Fin (m+1) => (i.val : ℤ)) he
  simp only [residue,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')] at hv
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hv)
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  exact Nat.lt_succ_of_le (Int.ofNat_le.mp (by rwa [Int.natCast_natAbs]))

def palette (B d D : ℕ) :
    (Fin B × (Fin d → Fin (B*D+1))) ≃ Fin (B * (B*D+1)^d) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fun]; simp)

end Label

/-- A fixed root suffices for existence of a proper colouring at every scale.
Pair the index in a fibre with all coordinates reduced modulo B*D+1. -/
def temp (c : V) (D : ℕ) (x : V) : Fin (B * (B*D+1)^d) :=
  palette B d D
    (number (A.fiber c (A.π c x)) (A.fiber_card ..) x ((A.mem_fiber ..).mpr rfl),
      fun i => residue (B*D) (A.π c x i))

theorem temp_inj (c : V) (D : ℕ) (x y : V)
    (hd : A.ρ x y ≤ D) (ht : A.temp c D x = A.temp c D y) : x = y := by
  have he := (palette B d D).injective ht
  have hπ : A.π c x = A.π c y := by
    funext i
    apply residue_inj (m := B*D)
    · rw [abs_sub_comm]
      exact (mem_box.mp (A.geom.upper c x y) i).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left B hd))
    · exact congrFun (congrArg Prod.snd he) i
  exact number_inj (hs := A.fiber_card c _) (ht := A.fiber_card c _)
    (congrArg (A.fiber c) hπ) (congrArg Prod.fst he)

theorem initial (c : V) (L : ℕ) :
    Cover.Initial A.ρ (A.temp c (Cover.conflict B L)) B L :=
  A.temp_inj c (Cover.conflict B L)

end Atlas
end Rounding
