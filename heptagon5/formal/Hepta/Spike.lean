module
public import Hepta.SharpPeak
public import Hepta.Flanking

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Gr Num Finset
variable {L : Layout 7} {g : Fin 5 → Placement} {m k n : ℕ} (D : Diagram g m) {b : Bool}

theorem spike (hb : (part g b).card=3 ∨ (part g b).card=4) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (h : D.Sing k) :
    D.Sing (7*k) ∨ (part g b).card=3 ∧ (
      (atOrder m k ∣ 42 ∧ SamePower (part g (!b)) (raise D.values k) 14 ∧ ¬ SamePower (part g b) (raise D.values k) 21) ∨
      (atOrder m k ∣ 28 ∧ SamePower (part g b) (raise D.values k) 7 ∧
        ¬ SamePower (part g (!b)) (raise D.values k) 14)) := by
  have hm : 0 < m := hu ▸ L.order_pos
  let a := raise D.values k
  have ha (i) : a i ^ m = 1 := by rw [show a i = D.values i^k from rfl,pow_right_comm,D.val_pow,one_pow]
  obtain ⟨v,hv,hc⟩ := lift_values hm ha
  have := cyc_ext hm
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ (Cyc m)
  have hf (l) : IsOfFinOrder (v l) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hm,hv l⟩
  have hv' : sqSum (part g b) v = sqSum (part g (!b)) v := by
    apply Subtype.ext
    simpa [sqSum,hc,a] using (D.sing_at (b:=b)).mp h
  have hmap {s : Finset (Fin 5)} {l} : SamePower s (raise v 7) l ↔ SamePower s a (7*l) := by
    constructor
    · intro hh u h₁ w h₂
      simpa [hc,raise,pow_mul] using congrArg (fun x : Cyc m => (x:ℂ)) (hh u h₁ w h₂)
    intro hh u h₁ w h₂
    apply Subtype.ext
    simpa [hc,raise,pow_mul] using hh u h₁ w h₂
  have keep (e : sqSum (part g b) (raise v 7) = sqSum (part g (!b)) (raise v 7)) :
      D.Sing (7*k) := by
    apply (D.sing_at (b:=b)).mpr
    rw [Nat.mul_comm]
    simpa [sqSum,hc,a,raise,pow_mul] using congrArg (fun x : Cyc m => (x:ℂ)) e
  have hc' := part_card g b
  rcases hb with hs|hs
  · have ht : (part g (!b)).card=2 := by omega
    rcases three hs ht hf hv' with e|e
    · exact .inl (keep e)
    refine .inr ⟨hs,?_⟩
    rcases sharp_class (fin_raise hf 7) hs ht e with ⟨x,y,z⟩|⟨x,y,z⟩
    · exact .inl ⟨D.order_dvd hm he hu (same_both (hmap.mp x) ((hmap.mp y).mul 3)),hmap.mp y,fun h' => z (hmap.mpr h')⟩
    have hw := (hmap.mp x).mul 4
    exact .inr ⟨D.order_dvd hm he hu (same_both hw (hmap.mp y)),hmap.mp x,fun h' => z (hmap.mpr h')⟩
  have ht : (part g (!b)).card=1 := by omega
  left
  apply keep
  rw [one ht (fin_raise hf 7)]
  exact four hs hf (hv'.trans (one ht hf))

end Hepta.Diagram

