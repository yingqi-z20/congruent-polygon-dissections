module
public import Hepta.FineCover

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

def Checked (n : ℕ) := ∀ k : ℕ, 2*k≤n → k.Coprime n → Covered n (1260/n*k)

variable {L : Layout 7} {n : ℕ} (F : Fan L n)

theorem check_fan (hd : n∣1260) (h : Checked n) (hc : |F.c|≤1)
    (hp : IsPrimitiveRoot F.η n) {u : ℂ} (hu : ‖u‖=1)
    (hg : ∀ z, F.g z=F.g 0+u*z) : False := by
  let : NeZero n := ⟨F.pos.ne'⟩
  have ha : IsPrimitiveRoot (ζ^(1260/n)) n :=
    prim.pow (by decide)
      (Nat.div_mul_cancel hd).symm
  obtain ⟨k,hk,he⟩ := ha.eq_pow_of_pow_eq_one F.cyc
  by_cases h₀ : 2*k≤n
  · have hc' := (ha.pow_iff_coprime F.pos k).mp (by rwa [he])
    rw [← pow_mul] at he
    exact apply_any F (h _ h₀ hc') hc he.symm hu hg
  have ho : (ζ^(1260/n))^(n-k)=F.other.η := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mp (F.unit.trans_ne one_ne_zero))
    change _=conj F.η * F.η
    rw [← he,← pow_add,Nat.sub_add_cancel hk.le,ha.pow_eq_one,he,
      mul_comm (conj _),mul_conj',F.unit]
    norm_num
  have hp' : IsPrimitiveRoot F.other.η n := by
    change IsPrimitiveRoot (conj F.η) n
    rw [← inv_eq_conj F.unit]
    exact hp.inv
  have hc' := (ha.pow_iff_coprime F.pos (n-k)).mp (by rwa [ho])
  rw [← pow_mul] at ho
  exact apply_any F.other (h _ (by omega) hc') hc ho.symm hu hg

end Hepta.Fine
