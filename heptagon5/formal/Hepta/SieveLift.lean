module
public import Hepta.SieveCount

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Function Matrix Module Finset
variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m) {L : Layout 7}
variable {I K : Type} [Fintype I] [Fintype K]

omit [Fintype K] in
theorem rotate_kill (N : Matrix K (Deck m) ℤ)
    (hn : ∀ u j z, N *ᵥ (fun v => (L.boundary j (translateView u (D.col v))).coeff z) = 0)
    (u j) : N.map (Int.castRingHom Mass) *ᵥ D.rotated L u j = 0 := by
  funext k
  let F v := L.boundary j (translateView u (D.col v))
  have h : ∑ v, N k v • F v = 0 := by
    apply AddMonoidAlgebra.ext
    ext z
    simp only [AddMonoidAlgebra.coeff_sum,_root_.sum_apply,
      AddMonoidAlgebra.coeff_smul,_root_.smul_apply,
      AddMonoidAlgebra.coeff_zero,_root_.zero_apply]
    simp only [zsmul_eq_mul]
    exact congrFun (hn u j z) k
  simpa only [map_sum,map_mul,map_intCast,zsmul_eq_mul,mulVec,dotProduct,
    Matrix.map_apply,Int.coe_castRingHom,map_zero,Pi.zero_apply,rotated,F] using
      congrArg (turnMass u) h

open PowerSeries in
omit [Fintype K] in
theorem extend_solution (N : Matrix K (Deck m) ℤ) (a : ℂ →+ ℂ) (W : Deck m → Ser)
    (h : (D.extend N).map (Jet.eval a) *ᵥ W = 0) :
    D.matrix.map (Jet.eval a) *ᵥ W = 0 ∧
    ∀ n, N.map (Int.castRingHom ℂ) *ᵥ (fun v => PowerSeries.coeff n (W v)) = 0 := by
  refine ⟨funext fun i => congrFun h (.inl i),?_⟩
  intro n
  funext k
  have ht := congrFun h (.inr k)
  simp only [extend,mulVec,dotProduct,Matrix.map_apply,fromRows_apply_inr,
    Matrix.of_apply,map_mul,map_ofNat,map_intCast,mul_assoc,← mul_sum,Pi.zero_apply] at ht
  have he := (mul_eq_zero.mp ht).resolve_left (by
    intro he
    have hh := congrArg (constantCoeff (R:=ℂ)) he
    rw [map_ofNat,map_zero] at hh
    norm_num at hh)
  simp_rw [← zsmul_eq_mul] at he
  simpa [mulVec,dotProduct,zsmul_eq_mul] using congrArg (PowerSeries.coeff n) he

open PowerSeries in
theorem lift_restricted (hg : L.realizes g) (h7 : 7 ∣ m)
    (B : Matrix I (Deck m) ℂ) (hb : D.restricts L B) (a : ℂ →+ ℂ) :
    ∃ S : Submodule ℂ (Profile m), 4 * groups m ≤ finrank ℂ S ∧ ∀ f ∈ S,
    ∃ W : Deck m → Ser, D.matrix.map (Jet.eval a) *ᵥ W = 0 ∧
      (∀ v, constantCoeff (W v) = f v) ∧
      ∀ n, B *ᵥ (fun v => PowerSeries.coeff n (W v)) = 0 := by
  obtain ⟨T,ht,N,hn,hs⟩ := split_rows B
  have h := D.extend_bound hg h7 N
    (D.rotate_kill N (fun u j z => hn _ (hb u j z)))
  refine ⟨_,h.trans (Jet.least _ (Jet.eval a)),?_⟩
  rintro f ⟨W,hW,he⟩
  obtain ⟨hd,hc⟩ := D.extend_solution N a W hW
  exact ⟨W,hd,he,fun n => hs _ (hc n)⟩

end Hepta.Diagram

