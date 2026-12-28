module
public import Hepta.NoZeroBlock

@[expose] public section
noncomputable section
namespace Hepta
open Gr
open scoped ComplexConjugate

namespace Diagram
variable {L : Layout 7} {g : Fin 5 → Placement} {m k : ℕ} {b : Bool} (D : Diagram g m)

theorem conj_eq {x : ℂ} (h : x*conj x = 1) : x ≠ 0 :=
  left_ne_zero_of_mul_eq_one h

theorem conj_copy {x A B : ℂ} (h : x * conj x = 1) (e : x * A = conj B) :
    x * B = conj A := by
  have ht := congrArg (starRingEnd ℂ) e
  rw [map_mul,starRingEnd_self_apply] at ht
  rw [← ht,← mul_assoc]
  exact (congrArg (· * conj A) h).trans (one_mul _)

def Links (b : Bool) (k : ℕ) (x : ℂ) :=
  x * D.sumAt k b = conj (D.sumAt k (!b))

theorem Links.left {D : Diagram g m} {x : ℂ} (e : D.Links b k x) (h : x*conj x = 1) :
    D.Links false k x := by
  cases b
  · exact e
  exact conj_copy h e

theorem Links.sing {D : Diagram g m} {x : ℂ} (e : D.Links b k x) (h : x*conj x = 1) :
    D.Sing k := by
  have ha : x * D.sumAt k false = conj (D.sumAt k true) := e.left h
  have hb := conj_copy h ha
  rw [D.sing_iff,← ha,← hb]
  ring

theorem axis_link (hg : L.realizes g) (hm : 0 < m)
    (ho : variation L ≠ 0 → Odd k) (hk : Odd k ∨ D.sumAt (k*7) (!b) ≠ 0)
    {x : ℂ} (hx : x*conj x = 1) (h : D.Links b (k*7) x) :
    (D.axis:ℂ)^(k*7) = x := by
  have hs := h.sing hx
  have ha : x*D.sumAt (k*7) false = conj (D.sumAt (k*7) true) := h.left hx
  have he := D.phase_axis (balance_of_mode hg (fun hv => (ho hv).neg_one_pow)
    (fun d => (D.sing_wave hm d _).mpr hs))
  refine mul_right_cancel₀ (b:=D.sumAt (k*7) false) ?_ (he.trans ha.symm)
  intro hz
  rw [hz,mul_zero] at ha
  have hh : D.sumAt (k*7) true = 0 :=
    (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp ha.symm
  rcases hk with ho'|hn
  · exact D.double_seven hg ho' ⟨hz,hh⟩
  apply hn
  cases b
  · exact hh
  exact hz

end Diagram

namespace Q42
variable {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}
    {n : Names g b f} {D : Diagram g 42} {z : ℂ} {w : Word}

theorem sixth {x : ℂ} (hx : IsPrimitiveRoot x 6) : x^2 - x + 1 = 0 := by
  have hm : x^3 = -1 := by
    have h : (x^3)^2 = 1^2 := by rw [← pow_mul,show 3*2=6 by decide,hx.pow_eq_one,one_pow]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left fun e =>
      (by decide : ¬6 ∣ 3) (hx.dvd_of_pow_eq_one _ e)
  have hn : x+1 ≠ 0 := by
    intro e
    apply (by decide : ¬6 ∣ 2)
    apply hx.dvd_of_pow_eq_one
    rw [eq_neg_of_add_eq_zero_left e]
    norm_num
  apply mul_left_cancel₀ hn
  linear_combination hm

theorem Spelling.sixth (s : Spelling n D z w) : IsPrimitiveRoot (z^7) 6 :=
  s.prim.pow (by decide) (by decide)

theorem Spelling.recast (s : Spelling n D z w) (i : Fin 5) (k : ℕ) :
    D.values (n.e i) ^ (k*7) = (z^7)^(w.atSlot i*k%6) := by
  rw [s.val,← pow_mul,pow_mod_eq s.sixth.pow_eq_one,← pow_mul]
  ring_nf

theorem Spelling.recast_inv (s : Spelling n D z w) (i : Fin 5) (k : ℕ) :
    conj (D.values (n.e i) ^ (k*7)) = (z^7)^((5*w.atSlot i*k)%6) := by
  have h : conj (z^7) = (z^7)^5 := by
    rw [← Complex.inv_eq_conj (s.sixth.norm'_eq_one (by decide))]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ',s.sixth.pow_eq_one])
  rw [s.recast,pow_mod_eq s.sixth.pow_eq_one,map_pow,h,pow_mod_eq s.sixth.pow_eq_one,← pow_mul,
    mul_assoc]

def Word.relation (w : Word) (f : Bool) (k t : ℕ) (d : ℂ) :=
  d^t * (1 + d^(w.a*k%6) + d^(w.b*k%6) + (if f then d^(w.c*k%6) else 0)) =
    1 + (if f then 0 else d^((5*w.c*k)%6))

theorem Spelling.link (s : Spelling n D z w) {k t} (h : w.relation f k t (z^7)) :
    D.Links b (k*7) ((z^7)^t) := by
  rw [Diagram.Links,Diagram.sumAt,Diagram.sumAt,n.side_sum,n.back_sum,map_add,
    apply_ite (starRingEnd ℂ),s.recast_inv,s.recast_inv]
  have ha : w.atSlot 1 = w.a := rfl
  have hb : w.atSlot 2 = w.b := rfl
  have hc : w.atSlot 4 = w.c := rfl
  have h₀ : w.atSlot 0 = 0 := rfl
  have h₃ : w.atSlot 3 = 0 := rfl
  cases f <;> simpa only [Word.relation,Bool.false_eq_true,ite_false,ite_true,map_zero,
    s.recast,h₀,h₃,ha,hb,hc,mul_zero,zero_mul,Nat.zero_mod,pow_zero] using h

end Q42
end Hepta
