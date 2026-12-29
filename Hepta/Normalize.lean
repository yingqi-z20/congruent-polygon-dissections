module
public import Hepta.Direct
public import Hepta.Mirror

@[expose] public section
noncomputable section
namespace Hepta
open Function Set Complex
open scoped ComplexConjugate

theorem index_pair {i j : Fin 5} (hne : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j := by
  let a := Equiv.swap (0 : Fin 5) i
  have h : a 1 ≠ i := fun he => (by decide : (1:Fin 5) ≠ 0)
    (a.injective (he.trans (by simp [a])))
  refine ⟨a.trans (Equiv.swap (a 1) j),?_,by simp⟩
  rw [Equiv.trans_apply,show a 0 = i from Equiv.swap_apply_left ..]
  exact Equiv.swap_apply_of_ne_of_ne h.symm hne

theorem turn_stable {x : Circle} (hx : x ^ 7 = 1) :
    turn x (frame 7 1) = frame 7 1 := by
  have he : (x : ℂ) ^ 7 = 1 := by rw [← Circle.coe_pow,hx,Circle.coe_one]
  rw [turn_frame]
  simp [frame,crown,he]

namespace Layout

/-- Common exponent of all orientation-preserving relative linear parts. -/
def Period (L : Layout 7) (m : ℕ) : Prop :=
  ∀ (i j : Fin 5) (t : ℂ) (a : Circle),
    (∀ z, L.f j z = t + a * L.f i z) → a ^ m = 1

variable {L : Layout 7} {m : ℕ}

def reindexTurn (L : Layout 7) (e : Equiv.Perm (Fin 5)) {x : Circle} (hx : x ^ 7 = 1) :
    Layout 7 := by
  let A := (rotation x).toIsometryEquiv
  let g := fun i => (L.f (e i)).trans A
  have ha (i) : g i '' L.P = A '' L.part (e i) := (image_image A (L.f (e i)) L.P).symm
  refine ⟨L.P,g,L.shape,L.thick,?_,?_⟩
  · simp_rw [ha]
    rw [← image_iUnion,e.surjective.iUnion_comp,show (⋃ i, L.part i) = _ from L.cover]
    exact turn_stable hx
  · intro i j h
    rw [ha,ha,← iso_int,← iso_int]
    exact disjoint_image_of_injective A.injective (L.apart (e.injective.ne h))

theorem reindex_apply (L : Layout 7) (e : Equiv.Perm (Fin 5)) {x : Circle}
    (hx : x ^ 7 = 1) (i z) : (L.reindexTurn e hx).f i z = x * L.f (e i) z := rfl

theorem Period.reindex (h : L.Period m) (e : Equiv.Perm (Fin 5))
    {x : Circle} (hx : x ^ 7 = 1) : (L.reindexTurn e hx).Period m := by
  intro i j t a he
  apply h (e i) (e j) (t/x) a
  intro z
  apply mul_left_cancel₀ (Circle.coe_ne_zero x)
  have hh := he z
  rw [reindex_apply,reindex_apply] at hh
  rw [hh,mul_add,mul_div_cancel₀ _ (Circle.coe_ne_zero _),mul_left_comm]

theorem Period.rebased (h : L.Period m) (a : Iso) : (L.rebase a).Period m := by
  intro i j t u he
  apply h i j t u
  intro z
  simpa [rebase] using he (a z)

theorem reindex_period (L : Layout 7) (e : Equiv.Perm (Fin 5))
    {x : Circle} (hx : x^7 = 1) : L.Period m ↔ (L.reindexTurn e hx).Period m := by
  refine ⟨fun h => h.reindex e hx,?_⟩
  intro h i j t a he
  apply h (e.symm i) (e.symm j) ((x:ℂ)*t) a
  intro z
  rw [reindex_apply,reindex_apply,e.apply_symm_apply,e.apply_symm_apply,he,mul_add,mul_left_comm]

theorem rebase_period (L : Layout 7) (b : Iso) :
    L.Period m ↔ (L.rebase b).Period m := by
  refine ⟨fun h => h.rebased b,?_⟩
  intro h i j t a he
  apply h i j t a
  intro z
  exact he (b.symm z)

theorem Period.rotation (h : L.Period m) (hr : L.HasRotation) : 7 ∣ m := by
  obtain ⟨i,j,u,_,hu,hn,he⟩ := hr
  have hm : u ^ m = 1 := h i j 0 u <| fun z => by simpa [rel] using he (L.f i z)
  by_contra h7
  have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7
  have hh := pow_gcd_eq_one.mpr ⟨hu,hm⟩
  rw [hc.gcd_eq_one,pow_one] at hh
  exact hn hh

theorem normalize_pair (hr : L.HasReflection) :
    ∃ L' : Layout 7, (∀ m, L.Period m ↔ L'.Period m) ∧
      (∀ z, L'.f 0 z = z) ∧ (∀ z, L'.f 1 z = conj z) := by
  obtain ⟨i,j,u,hne,hu,he⟩ := hr
  obtain ⟨e,h₀,h₁⟩ := index_pair hne
  let x := u ^ 3
  have hx : x^7 = 1 := by rw [show x = u^3 from rfl,← pow_mul,mul_comm,pow_mul,hu,one_pow]
  have ht : (x:ℂ) * u = conj (x:ℂ) := by
    rw [← inv_eq_conj (Circle.norm_coe x),← Circle.coe_inv,← Circle.coe_mul,Circle.coe_inj,
      ← mul_eq_one_iff_eq_inv]
    change u^3*u*u^3 = 1
    rw [← pow_succ,← pow_add]; exact hu
  let T := L.reindexTurn e hx
  have hm (z) : T.f 1 z = conj (T.f 0 z) := by
    have hh : L.f j z = u * conj (L.f i z) := by simpa [rel] using he (L.f i z)
    rw [show T = _ from rfl,reindex_apply,reindex_apply,h₀,h₁,hh,
      ← mul_assoc,ht,map_mul]
  refine ⟨T.rebase (T.f 0),fun m => (L.reindex_period e hx).trans (T.rebase_period _),?_,?_⟩
  · intro z
    exact (T.f 0).apply_symm_apply z
  · intro z
    change T.f 1 ((T.f 0).symm z) = _
    rw [hm,IsometryEquiv.apply_symm_apply]

theorem normalized_pack (h₀ : ∀ z, L.f 0 z = z) (h₁ : ∀ z, L.f 1 z = conj z) :
    ∃ q, L.realizes (Mirror.pack q) ∧
      (∀ i z, (q i).atPt z = L.f i.succ.succ z) ∧
      (∀ m, L.Period m → ∀ i, (q i).u^m = 1) := by
  obtain ⟨g,hg,he⟩ := L.exact_form
  let q := fun i : Fin 3 => g i.succ.succ
  refine ⟨q,?_,(fun i z => he i.succ.succ z),?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [Mirror.pack_zero,Placement.image_eq,part]
      exact congrArg (fun f => f '' L.P) (funext (fun z => by
        simpa [Placement.atPt,Mirror.one] using h₀ z))
    · rw [show (0 : Fin 4).succ = 1 from rfl,Mirror.pack_one,Placement.image_eq,part]
      exact congrArg (fun f => f '' L.P) (funext (fun z => by
        simpa [Placement.atPt,Mirror.flip] using h₁ z))
    · rw [Mirror.pack_more]
      exact hg _
  · intro m h i
    have hh (z) : L.f i.succ.succ z = (q i).atPt z := (he _ _).symm
    cases hr : (q i).rev
    · exact h 0 i.succ.succ (q i).t (q i).u (fun z => by rw [h₀,hh,Placement.atPt,hr]; rfl)
    · exact h 1 i.succ.succ (q i).t (q i).u (fun z => by rw [h₁,hh,Placement.atPt,hr]; rfl)

end Layout
end Hepta
