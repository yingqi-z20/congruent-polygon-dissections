module
public import Hepta.Projection

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset

namespace ModFive
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def band (m : ℕ) (v : View) := (v.2:ℂ)^m = 1
instance (m : ℕ) (v : View) : Decidable (band m v) := by unfold band; infer_instance

theorem active (p : ℂ →+ ℂ) (m : ℕ) (b : View → R)
    (hb : ∀ v, aug (b v) = if band m v then 1 else 0) :
    test p b plus ≠ 0 := by
  let d := Nat.gcd 7 m
  have hd : d = 1 ∨ d = 7 :=
    (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (Nat.gcd_dvd_left 7 m)
  have hp : 0 < d := by omega
  obtain ⟨hf,ht⟩ := hit_count hp (root_primitive hp) (fun _ => 0)
  let f := fun v : View => weight (hit d v.2 0)
  have hfin : HasFiniteSupport f := (Set.finite_univ.prod hf).subset
    (fun v hv => ⟨Set.mem_univ _,hv⟩)
  have he (v : View) : aug (b v * project p (plus v)) = Int.castRingHom (ZMod 5) (f v) := by
    simp only [map_mul,hb,f,plus,hit,d,pow_gcd_eq_one,band]
    split_ifs <;> simp_all only [proj_X,aug_Y,weight_X,map_zero,map_one,mul_one,mul_zero,
      and_self,not_true_eq_false, and_false,false_and]
  have hw : (∑ᶠ v, f v) = 2 * (d : ℤ) := by rw [double_weight hf,ht]
  intro hz
  have ha := congrArg aug hz
  rw [test,map_finsum aug (test_finite p b plus_finite),map_zero] at ha
  simp_rw [he] at ha
  rw [← map_finsum _ hfin,hw] at ha
  rcases hd with h|h <;> rw [h] at ha <;> revert ha <;> decide

variable {L : Layout 7} {g : Fin 5 → Placement} {p : ℂ →+ ℂ} {b c : View → R}

theorem prog (hg : L.realizes g) (h : Fits g p b c) (j : ℕ) :
    Y (p (root 7 ^ j)) * test p b plus + Y (-p (root 7 ^ j)) * test p b (plus ∘ negView)
    = Y (p 1) * test p b plus + Y (-p 1) * test p b (plus ∘ negView) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have eq := projected hg h j
    simp only [edge,opp,map_sub,proj_X,map_neg] at eq
    linear_combination eq

/-- All projected vertices coincide or their pairwise sums, for unequal
vertices, are the same. -/
theorem pair (hg : L.realizes g) (h : Fits g p b c) (j : ℕ) :
    p (root 7 ^ j) = p 1 ∨
    Y (p (root 7 ^ j) + p 1) * test p b plus = test p b (plus ∘ negView) := by
  let a := p (root 7 ^ j)
  let d := p 1
  let A := test p b plus
  let B := test p b (plus ∘ negView)
  have hp : Y a*A + Y (-a)*B = Y d*A + Y (-d)*B := prog hg h j
  have hm : Y (a+d) * (Y (-a) * B) = Y d * B := by
    rw [← mul_assoc,Y_mul,show a+d+-a=d by abel]
  have hn : Y (a+d) * (Y (-d) * B) = Y a * B := by rw [← mul_assoc,Y_mul,add_neg_cancel_right]
  have he : (Y a - Y d)*(Y (a+d)*A - B) = 0 := by
    linear_combination Y (a+d) * hp - hm + hn
  exact (mul_eq_zero.mp he).imp (fun e => Y_inj (sub_eq_zero.mp e)) sub_eq_zero.mp

theorem collision (hg : L.realizes g) (h : Fits g p b c) (ha : test p b plus ≠ 0) :
    p (root 7) = p 1 ∨ p ((root 7)^2) = p 1 ∨ p ((root 7)^2) = p (root 7) := by
  have hh := pair hg h 1
  rw [pow_one] at hh
  rcases hh with e|e
  · exact .inl e
  right
  rcases pair hg h 2 with f|f
  · exact .inl f
  exact .inr (add_right_cancel (Y_inj (mul_right_cancel₀ ha (f.trans e.symm))))

end ModFive
end Hepta
