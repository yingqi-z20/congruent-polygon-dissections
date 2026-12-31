module

public import Rounding.Period
public import Rounding.ExchangeBasic

@[expose] public section

/-! Regroup the transport sum at a fixed edge by lattice site and kind.
Only finitely many source stars occur at each site, so the argument
applies to unbounded edge weights without any global summability condition. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I : Type} {d B : ℕ} {G : Graph V E}

theorem flux_hasSum (A : Atlas G d B) (c : V) (kind : E → I) (z : E → ℝ)
    (x : Grid d) (i : I) :
    HasSum (fun e => if A.π c (G.src e) = x ∧ kind e = i then z e else 0)
      (G.flux (A.π c) kind z x i) := by
  unfold flux
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s := (A.fiber c x).biUnion A.star)
  intro e he
  apply ite_eq_right
  intro h
  exact he (Finset.mem_biUnion.mpr ⟨G.src e,(A.mem_fiber ..).mpr h.1,
    (A.mem_star ..).mpr (.inl rfl)⟩)

variable [Fintype I]

/-- A source at u uses the path at u−t, so the weight of the path
at x is the flux at x+t. -/
theorem moved_regroup (A : Atlas G d B) (c : V) (kind : E → I)
    (T : Grid d → I → List (E × Bool)) (z : E → ℝ) (t : Grid d) (a : E)
    (X : Finset (Grid d)) (hx : ∀ x i, net (T x i) a ≠ 0 → x ∈ X) :
    moved z (G.transport (A.π c) kind T t) a =
      ∑ p ∈ X ×ˢ (Finset.univ : Finset I),
        G.flux (A.π c) kind z (p.1+t) p.2 * net (T p.1 p.2) a := by
  let f (p : Grid d × I) (e : E) :=
    (if A.π c (G.src e) = p.1+t ∧ kind e = p.2 then z e else 0) * net (T p.1 p.2) a
  have hf (p : Grid d × I) (_ : p ∈ X ×ˢ (Finset.univ : Finset I)) :
      HasSum (f p) (G.flux (A.π c) kind z (p.1+t) p.2 * net (T p.1 p.2) a) :=
    (flux_hasSum A c kind z (p.1+t) p.2).mul_right _
  apply HasSum.tsum_eq
  apply (hasSum_sum hf).congr_fun
  intro e
  rw [Finset.sum_eq_single (A.π c (G.src e)-t,kind e)]
  · simp only [f,sub_add_cancel,and_self,ite_true,transport]
  · rintro ⟨x,i⟩ _ hi
    have h : ¬ (A.π c (G.src e) = x+t ∧ kind e = i) := by
      rintro ⟨h₁,h₂⟩
      exact hi (Prod.ext (sub_eq_iff_eq_add.mpr h₁).symm h₂.symm)
    simp only [f,ite_eq_right h,zero_mul]
  · intro h
    have he : net (T (A.π c (G.src e)-t) (kind e)) a = 0 :=
      not_ne_iff.mp fun hn => h (Finset.mem_product.mpr
        ⟨hx _ _ hn,Finset.mem_univ _⟩)
    simp only [f,he,mul_zero]

end Rounding.Graph
