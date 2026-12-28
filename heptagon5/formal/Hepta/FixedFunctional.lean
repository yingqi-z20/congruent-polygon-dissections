module
public import Hepta.Lattice
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! A finite projection for the translation lattice.  No rational coefficient
hypothesis on the original translations is used. -/

@[expose] public section
noncomputable section
namespace Hepta.Lat
open Function Module

variable {p n : ℕ} [Fact p.Prime]

theorem invariant_vector {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Nontrivial V]
    (A : Module.End (ZMod p) V) (ha : A^(p^n) = 1) : ∃ x, x ≠ 0 ∧ A x = x := by
  have hc : CharP (Module.End (ZMod p) V) p := by
    let ι := algebraMap (ZMod p) (Module.End (ZMod p) V)
    refine ⟨fun k => ?_⟩
    have he := (map_eq_zero_iff ι ι.injective (x := (k:ZMod p)))
    rw [map_natCast] at he
    exact he.trans (CharP.cast_eq_zero_iff _ _ _)
  have hh : (A-1)^(p^n) = 0 := by
    rw [sub_pow_char_pow_of_commute p n (Commute.one_right _),ha,one_pow,sub_self]
  by_contra! hn
  have hi : Injective (A-1 : Module.End (ZMod p) V) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact by_contra fun e => hn x e (sub_eq_zero.mp hx)
  obtain ⟨y,hy⟩ := exists_ne (0 : V)
  exact hy ((hi.iterate (p^n)) (by rw [← pow_apply_eq_iterate,← pow_apply_eq_iterate,hh]; rfl))

variable {L : AddSubgroup ℂ}

theorem functional (hL : L.FG) [Nontrivial L] : ∃ f : L →+ ZMod p, f ≠ 0 := by
  classical
  have hfg : Module.Finite ℤ L := Module.Finite.of_fg (L.fg_toIntSubmodule_iff.mpr hL)
  let B := Module.Free.chooseBasis ℤ L
  obtain ⟨i⟩ := B.index_nonempty
  let f := (Int.castRingHom (ZMod p)).toAddMonoidHom.comp (B.coord i).toAddMonoidHom
  refine ⟨f,fun e => ?_⟩
  have he := DFunLike.congr_fun e (B i)
  simp [f,B.coord_apply] at he

def pre {G : Type*} [AddCommGroup G] (R : Type*) [Field R] (a : G →+ G) :
    Module.End R (G →+ R) where
  toFun f := f.comp a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pre_pow {G : Type*} [AddCommGroup G] (R : Type*) [Field R] (a : G →+ G) (k : ℕ)
    (f : G →+ R) (x) : ((pre R a ^ k) f) x = f (a^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,iterate_succ_apply]
    exact ih (a x)

/-- For an action of prime power order on a nontrivial lattice, the
dual mod p has a nontrivial fixed point. -/
theorem invariant (hL : L.FG) [Nontrivial L] (a : L →+ L)
    (ha : ∀ x, a^[p^n] x = x) : ∃ f : L →+ ZMod p, f ≠ 0 ∧ ∀ x, f (a x) = f x := by
  obtain ⟨f,hf⟩ := functional (p := p) hL
  have hn : Nontrivial (L →+ ZMod p) := ⟨f,0,hf⟩
  have h : (pre (ZMod p) a)^(p^n) = 1 := by
    apply LinearMap.ext
    intro g
    apply AddMonoidHom.ext
    intro x
    rw [pre_pow,ha]
    rfl
  obtain ⟨g,hg,he⟩ := invariant_vector _ h
  exact ⟨g,hg,fun x => DFunLike.congr_fun he x⟩

end Hepta.Lat

