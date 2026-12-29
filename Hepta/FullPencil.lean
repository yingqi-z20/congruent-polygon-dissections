module
public import Hepta.ActiveSet

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

open scoped Classical in
def exceptions := (univ : Finset (Fin F.m)).filter fun i => F.D.Sing i.val ∧ ¬F.D.agrees i.val

theorem exceptional {i : Fin F.m} : i ∈ F.exceptions ↔ F.D.Sing i.val ∧ ¬F.D.agrees i.val := by
  classical
  simp [exceptions]

theorem exceptions_size : F.exceptions.card ≤ 12 := by
  obtain ⟨n,hn,e⟩ := F.narrow
  have hs : F.exceptions ⊆ modes F.m n := fun i hi =>
    mem_modes.mpr (e _ (F.exceptional.mp hi).1 (F.exceptional.mp hi).2)
  exact ((card_le_card hs).trans (modes_le F.mpos (show 0<n by omega))).trans
    (by rcases hn with rfl|rfl|rfl <;> decide)

theorem focus (hv : F.D.Strand u w y) (h : ∀ i ∈ F.exceptions, u i.val false=0) :
    F.focused u := by
  intro j hn
  let i : Fin F.m := ⟨j%F.m,Nat.mod_lt j F.mpos⟩
  have e : u j = u i.val := (Function.Periodic.map_mod_nat hv.periodic j).symm
  rw [e]
  by_contra ht
  apply ht
  apply F.vanish hv
  apply h i
  apply F.exceptional.mpr
  refine ⟨F.live hv ht,fun ha => hn ?_⟩
  have hh := F.agree_at ha (F.hm.trans (dvd_mul_right F.m (j/F.m)))
  change F.D.agrees (j%F.m+F.m*(j/F.m)) at hh
  rwa [Nat.mod_add_div] at hh

theorem lit_lower : 4*groups F.m ≤ (F.exceptions ∪ (F.lit F.r ∪ F.lit (F.h-F.r))).card := by
  classical
  let I := F.exceptions ∪ (F.lit F.r ∪ F.lit (F.h-F.r))
  rw [← Fintype.card_coe]
  apply F.D.need_coordinates F.realizes F.L.seven_dvd_order (fun i : ↥I => i.val.val) (fun _ => false)
  intro u w y hv hz i
  have hc := F.focus hv (fun l hl => hz ⟨l,mem_union.mpr (.inl hl)⟩)
  apply F.vanish hv
  by_contra hn
  have ha : F.active i := ⟨u,w,y,hv,hc,hn⟩
  have ht : F.D.agrees i.val := by_contra fun h => hn (by rw [hc _ h,Pi.zero_apply])
  apply hn
  apply hz ⟨i,mem_union.mpr (.inr (mem_union.mpr ?_))⟩
  rw [F.lit_iff,F.lit_iff]
  exact (F.agree_grid.mp ht).imp (fun e => ⟨e,ha⟩) (fun e => ⟨e,ha⟩)

/-- The original endpoint lower bound forces a pencil with nontrivial kernel
at every complex parameter, including zero. -/
theorem full (hh : 6 < F.h) (hb : F.exceptions.card+12 < 4*groups F.m) :
    ∃ s, F.D.agrees s ∧ F.Full s := by
  by_contra! hn
  have h₁ := F.basic
  have h₂ : F.D.agrees (F.h-F.r) := F.opposite (by rw [Nat.add_sub_of_le
    (show F.r ≤ F.h from Nat.div_le_self _ _)]) h₁
  have ha := F.lit_size hh h₁ (hn _ h₁)
  have hc := F.lit_size hh h₂ (hn _ h₂)
  have h := F.lit_lower.trans (card_union_le ..)
  have := card_union_le (F.lit F.r) (F.lit (F.h-F.r))
  omega

end Hepta.Mirror.Frame

