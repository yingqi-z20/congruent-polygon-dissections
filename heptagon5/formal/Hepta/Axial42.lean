module
public import Hepta.Phase42

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Gr Num
open scoped ComplexConjugate

def Word.onlyEven (w : Word) (f : Bool) :=
  each42 (fun k => !(w.detect f k) || (k%2 == 0))

variable {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}
    {n : Names g b f} {D : Diagram g 42} {z : ℂ} {w : Word}

theorem Spelling.even (s : Spelling n D z w) (hg : L.realizes g)
    (hn : w.onlyEven f = true) : variation L = 0 := by
  by_contra hv
  obtain ⟨k,hk,ho⟩ := D.choice (by decide) hg
  have h : raise D.values (k%42) = raise D.values k :=
    funext fun i => pow_mod_eq (D.val_pow i) k
  have hr : D.Sing (k%42) := by rw [Diagram.Sing,h]; exact hk
  have ht := extract42 hn (Nat.mod_lt k (by decide))
  simp only [s.detect hr,Bool.not_true,Bool.false_or,beq_iff_eq] at ht
  obtain ⟨v,hv⟩ := ho hv
  omega

theorem Spelling.illegal {n : Names g b false} (s : Spelling n D z ⟨2,16,9⟩)
    (hg : L.realizes g) : False := by
  apply D.double_seven hg (by decide : Odd 1)
  have hx := Q42.sixth s.sixth
  have ha : D.sumAt (1*7) b = 0 := by
    rw [Diagram.sumAt,n.side_sum,s.recast,s.recast,s.recast]
    change 1 + (z^7)^2 + (z^7)^4 + 0 = 0
    generalize z^7 = d at *
    linear_combination (d^2+d+1)*hx
  have hb : D.sumAt (1*7) (!b) = 0 := by
    rw [Diagram.sumAt,n.back_sum,s.recast]
    change 1 + D.values (n.e 4) ^ (1*7) = 0
    rw [s.recast]
    change 1 + (z^7)^3 = 0
    generalize z^7 = d at *
    linear_combination (d+1)*hx
  cases b
  · exact ⟨ha,hb⟩
  exact ⟨hb,ha⟩

/-- The phase is prescribed modulo the sixth roots for an odd constraint
and modulo the cube roots for an even constraint. -/
def OrderPhase (D : Diagram g 42) (z : ℂ) (k t : ℕ) :=
  (D.axis:ℂ)^(k*7) = (z^7)^(k*t)

theorem Spelling.phase (s : Spelling n D z w) (hg : L.realizes g) {k t}
    (hk : Odd k ∨ (f = true ∧ w.onlyEven f = true))
    (h : ∀ d : ℂ, d^2-d+1 = 0 → w.relation f k (k*t) d) : OrderPhase D z k t := by
  have h1 : variation L ≠ 0 → Odd k := by
    intro hv
    exact hk.resolve_right fun ht => hv (s.even hg ht.2)
  have h2 : Odd k ∨ D.sumAt (k*7) (!b) ≠ 0 := by
    apply hk.imp_right
    intro hf
    rw [Diagram.sumAt,n.back_sum,ite_eq_left hf.1]
    have he := (show D.values (n.e 3) = z^0 from s.val 3).trans (pow_zero _)
    simp [he]
  apply D.axis_link hg (by decide) h1 h2 _ (s.link (h _ (Q42.sixth s.sixth)))
  have hn := s.sixth.norm'_eq_one (by decide)
  rw [← Complex.inv_eq_conj (by rw [norm_pow,hn,one_pow])]
  exact mul_inv_cancel₀ (pow_ne_zero _ (s.sixth.ne_zero (by decide)))

theorem OrderPhase.closed {k t} (hp : OrderPhase D z k t) (hk : k ∣ 6)
    (hz : IsPrimitiveRoot z 42) : D.axis^42 = 1 := by
  apply Circle.coe_injective
  obtain ⟨j,hj⟩ := hk
  rw [Circle.coe_pow,Circle.coe_one]
  calc
    _ = (D.axis:ℂ)^(k*7*j) := congrArg ((D.axis:ℂ)^·) (by rw [mul_right_comm,← hj]; rfl)
    _ = z^(42*t) := by
      rw [pow_mul,hp,← pow_mul,← pow_mul,mul_right_comm k,← hj,← mul_assoc]
      rfl
    _ = 1 := by rw [pow_mul,hz.pow_eq_one,one_pow]

end Hepta.Q42
