module
public import Hepta.PeakCollision
public import Hepta.TwinMode

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Gr Num Finset
variable {L : Layout 7} {g : Fin 5 → Placement} {m k : ℕ} (D : Diagram g m)

theorem promote (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z)
    (hu : L.turnOrder = m) (h : D.Sing k) :
    D.Sing (7*k) ∨ atOrder m k ∣ 42 ∨ atOrder m k ∣ 28 := by
  have hm : 0 < m := hu ▸ L.order_pos
  obtain ⟨b,hb⟩ := larger hg
  let a := raise D.values k
  have ha (i) : a i ^ m = 1 := by rw [show a i = D.values i^k from rfl,pow_right_comm,D.val_pow,one_pow]
  obtain ⟨v,hv,hc⟩ := lift_values hm ha
  have := cyc_ext hm
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ (Cyc m)
  have hf (l) : IsOfFinOrder (v l) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hm,hv l⟩
  have hv' : sqSum (part g b) v = sqSum (part g (!b)) v := by
    apply Subtype.ext
    simpa [sqSum,hc,a] using (D.sing_at (b:=b)).mp h
  have hmap {s : Finset (Fin 5)} {l} (hh : SamePower s v l) : SamePower s a l := by
    intro u h₁ w h₂
    simpa [hc] using congrArg (fun x : Cyc m => (x:ℂ)) (hh u h₁ w h₂)
  rcases peak_or hf (part_card g b) hb hv' with e|e
  · left
    apply (D.sing_at (b:=b)).mpr
    rw [Nat.mul_comm]
    simpa [sqSum,hc,a,raise,pow_mul] using congrArg (fun x : Cyc m => (x:ℂ)) e
  right
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · exact .inl (D.order_dvd hm he hu (same_both (hmap x) (hmap y)))
  exact .inr (D.order_dvd hm he hu (same_both (hmap x) (hmap y)))

end Hepta.Diagram

