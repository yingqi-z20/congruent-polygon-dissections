module
public import Hepta.Blocks84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror Finset
noncomputable section

namespace Block

variable {g : Fin 5 → Placement} {m : ℕ} {D : Diagram g m}
    {s : List ℕ} (a : D.axis=1) (p : ∀ j, (D.base j).b ≠ 0)
    (d : ∀ {j}, j<84 → ((D.base j).det=0 ↔ j ∈ s))

include a p d in
theorem compel (b : Block) (hb : ok s b) (h : ¬ D.Observe b.slots b.extra) : Holds D b := by
  have sing {i : ℕ} (hi : i ∈ s) (hl : i<84) := (d hl).mpr hi
  have reg {i : ℕ} (hi : i ∉ s) (hl : i<84) := mt (d hl).mp hi
  cases b with
  | solo j =>
    obtain ⟨hl,h₀,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true hb
    obtain ⟨u,w,y,hv,i,hi,he⟩ := paid (b:=.solo j) h
    rw [slots,List.mem_singleton] at hi
    subst i
    have hh := hv.second a (j:=j) (reg h₁ (by omega)) (sing h₂ (by omega)) (reg h₃ (by omega))
    rw [hv.absent a (reg h₀ (by omega)),hv.absent a (reg h₄ hl),hv.resolved a (p (j+2))] at hh
    rw [Holds]
    apply (mul_eq_zero.mp (show D.amplitude (j+2) u * _=0 from ?_)).resolve_left (div_ne_zero he (p _))
    rwa [← D.skip_smul,smul_zero]
  | up j =>
    obtain ⟨hl,h₁,h₂⟩ := of_decide_eq_true hb
    obtain ⟨u,w,y,hv,i,hi,he⟩ := paid (b:=.up j) h
    rw [slots,List.mem_singleton] at hi
    subst i
    have ht := hv.one j
    simp only [D.as_panel a,hv.absent a (reg h₂ hl),map_zero,add_zero,hv.resolved a (p j)] at ht
    have hh := congrArg (D.base (j+1)).left ht
    rw [map_add,show D.panel (j+1) 0 0=D.base (j+1) from rfl,Panel.cancel _ (sing h₁ (by omega)),
      zero_add,map_smul,map_smul,smul_eq_mul,map_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (div_ne_zero he (p _))
  | down j =>
    obtain ⟨hl,h₀,h₁⟩ := of_decide_eq_true hb
    obtain ⟨u,w,y,hv,i,hi,he⟩ := paid (b:=.down j) h
    rw [slots,List.mem_singleton] at hi
    subst i
    have ht := hv.one j
    simp only [D.as_panel a,hv.absent a (reg h₀ (by omega)),map_zero,zero_add,hv.resolved a (p (j+2))] at ht
    have hh := congrArg (D.base (j+1)).left ht
    rw [map_add,show D.panel (j+1) 0 0=D.base (j+1) from rfl,Panel.cancel _ (sing h₁ (by omega)),
      zero_add,map_smul,map_smul,smul_eq_mul,map_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (div_ne_zero he (p _))
  | pair j =>
    obtain ⟨hl,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true hb
    have pair {u w y} (hv : D.Strand u w y) := hv.pair a (j:=j) (reg h₀ (by omega))
      (reg h₁ (by omega)) (sing h₂ (by omega)) (reg h₃ (by omega)) (sing h₄ (by omega))
      (reg h₅ (by omega)) (reg h₆ hl) (p _) (p _)
    obtain ⟨u,w,y,hv,he,ht⟩ := pair_paid (j:=j) h (j+2) (by simp)
    obtain ⟨u',w',y',hv',he',ht'⟩ := pair_paid (j:=j) h (j+4) (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left] at ht ht'
    have hn : D.amplitude (j+4) u ≠ 0 := div_ne_zero (ht.resolve_left (not_not.mpr he)) (p _)
    have hn' : D.amplitude (j+2) u' ≠ 0 := div_ne_zero (ht'.resolve_right (not_not.mpr he')) (p _)
    have hA := pair hv
    have hB := pair hv'
    rw [show D.amplitude (j+2) u=0 by simp [Diagram.amplitude,he]] at hA
    rw [show D.amplitude (j+4) u'=0 by simp [Diagram.amplitude,he']] at hB
    simp only [Residual.holds,zero_mul,zero_add,add_zero,mul_eq_zero,hn,hn',false_or] at hA hB
    exact ⟨hB.1,hA.1,hB.2,hA.2⟩

end Block
end
end Hepta.Q84

