module
public import Hepta.JetMode

@[expose] public section
noncomputable section
namespace Hepta.Jet
open Module Function

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (P Q : Fin 7 → V →ₗ[ℂ] ℂ)

def wide (i : Fin 7) := ∀ a b, ∃ x, P i x = a ∧ Q i x = b

def live (i : Fin 7) := ∃ x, P i x ≠ 0 ∨ Q i x ≠ 0

theorem one_observer (i : Fin 7) (h : ¬wide P Q i) :
    ∃ T : V →ₗ[ℂ] ℂ, ∀ x, T x = 0 → P i x = 0 ∧ Q i x = 0 := by
  by_cases hx : ∀ x, P i x = 0 → Q i x = 0
  · exact ⟨P i, fun x he => ⟨he,hx x he⟩⟩
  refine ⟨Q i, fun x he => ⟨?_,he⟩⟩
  by_contra hn
  push Not at hx
  obtain ⟨y,hy,hn'⟩ := hx
  apply h
  intro a b
  refine ⟨(a / P i x) • x + (b / Q i y) • y,?_⟩
  simp [he,hy,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn']

theorem seven_inadequate (hd : 8 ≤ finrank ℂ V) (T : Fin 7 → V →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ i, T i x = 0) → x = 0) : False := by
  have hi : Injective (LinearMap.pi T) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x e => h x (congrFun e))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_fin] at hb
  omega

/-- For seven pairs of scalar observations, dimension at least eight
forces a two-dimensional pair. If the distinguished pair is the only
one, each other pair has a nontrivial image. -/
theorem seven_pairs (hd : 8 ≤ finrank ℂ V)
    (h : ∀ x, (∀ i, P i x = 0 ∧ Q i x = 0) → x = 0) :
    (∃ i, i ≠ 0 ∧ wide P Q i) ∨ (wide P Q 0 ∧ ∀ i, i ≠ 0 → live P Q i) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro he
  push Not at he
  have hw : wide P Q 0 := by
    by_contra hf
    have ht (i) : ¬wide P Q i := by
      by_cases hi : i = 0
      · exact hi ▸ hf
      · exact he i hi
    choose T hT using fun i => one_observer P Q i (ht i)
    exact seven_inadequate hd T fun x hx => h x fun i => hT i x (hx i)
  refine ⟨hw,?_⟩
  intro k hk
  by_contra hf
  unfold live at hf
  push Not at hf
  have ht (i : Fin 7) : ∃ T : V →ₗ[ℂ] ℂ, i ≠ 0 →
      ∀ x, T x = 0 → P i x = 0 ∧ Q i x = 0 := by
    by_cases hi : i = 0
    · exact ⟨0,fun h => (h hi).elim⟩
    obtain ⟨T,hT⟩ := one_observer P Q i (he i hi)
    exact ⟨T,fun _ => hT⟩
  choose T hT using ht
  let U (i : Fin 7) := if i = 0 then P 0 else if i = k then Q 0 else T i
  apply seven_inadequate hd U
  intro x hx
  apply h
  intro i
  by_cases hi : i = 0
  · subst i
    exact ⟨by simpa only [U,ite_true] using hx 0,
      by simpa only [U,ite_eq_right hk,ite_true] using hx k⟩
  by_cases he : i = k
  · exact he.symm ▸ hf x
  exact hT i hi x (by simpa [U,hi,he] using hx i)

end Hepta.Jet

