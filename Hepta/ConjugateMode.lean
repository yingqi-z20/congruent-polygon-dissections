module
public import Hepta.Relay

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate


variable {m : ℕ} {g : Fin 5 → Placement} (D : Diagram g m)

def opp (m j : ℕ) : ℕ := m - j%m

theorem add_opp [NeZero m] (j : ℕ) : m ∣ j + opp m j := by
  apply Nat.modEq_zero_iff_dvd.mp
  have ht : j ≡ j%m [MOD m] := (Nat.mod_mod j m).symm
  refine (ht.add_right (opp m j)).trans ?_
  rw [opp,Nat.add_sub_of_le (Nat.mod_lt j (NeZero.pos m)).le]
  exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl

def reflectMode (m : ℕ) (u : ℕ → Duo) (j : ℕ) : Duo := star (u (opp m j))

theorem reflect_period (m) (u : ℕ → Duo) (j) :
    reflectMode m u (j+m) = reflectMode m u j := by simp [reflectMode,opp]

theorem reflect_eq [NeZero m] {j k : ℕ} (h : m ∣ j+k)
    {u : ℕ → Duo} (hu : Function.Periodic u m) :
    reflectMode m u j = star (u k) := by
  have e : opp m j ≡ k [MOD m] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl j)
    ((Nat.modEq_zero_iff_dvd.mpr (add_opp j)).trans (Nat.modEq_zero_iff_dvd.mpr h).symm)
  exact congrArg star ((hu.map_mod_nat _).symm.trans
    ((congrArg u (show opp m j % m = k % m from e)).trans (hu.map_mod_nat _)))

theorem term_reflect [NeZero m] {j k : ℕ} (h : m ∣ j+k)
    {u : ℕ → Duo} (hu : Function.Periodic u m) (p q) :
    D.term j p q (reflectMode m u j) = star (D.term k q p (u k)) := by
  rw [reflect_eq h hu]
  have unit (x : Cycle m) : xy x ^ j = conj (xy x ^ k) := by
    rw [map_pow,xy_conj,inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    obtain ⟨l,he⟩ := h
    rw [he,pow_mul,xy_pow,one_pow]
  funext b
  simp only [term,Pi.star_apply,← starRingEnd_apply,map_sum,map_mul,map_pow,starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unit,map_pow]; ring

namespace Strand
variable {D} {u w y : ℕ → Duo} (h : D.Strand u w y)
include h

theorem reflect [NeZero m] :
    D.Strand (reflectMode m u) (reflectMode m w) (reflectMode m y) := by
  refine ⟨reflect_period _ _,reflect_period _ _,reflect_period _ _,?_,?_,?_⟩
  · intro j
    rw [D.term_reflect (add_opp j) h.periodic,h.zero,star_zero]
  · intro j
    let k := opp m (j+2)
    have h0 : m ∣ j+2+k := add_opp _
    have h1 : m ∣ j+1+(k+1) := by rwa [show j+1+(k+1)=j+2+k by omega]
    have h2 : m ∣ j+(k+2) := by rwa [show j+(k+2)=j+2+k by omega]
    rw [D.term_reflect h1 h.periodicW,D.term_reflect h2 h.periodic,
      D.term_reflect h0 h.periodic,add_comm (star (D.term (k+2) _ _ _)),← star_add,← star_add,
      h.one,star_zero]
  · intro j
    let k := opp m (j+4)
    have h0 : m ∣ j+4+k := add_opp _
    have h1 : m ∣ j+3+(k+1) := by rwa [show j+3+(k+1)=j+4+k by omega]
    have h2 : m ∣ j+2+(k+2) := by rwa [show j+2+(k+2)=j+4+k by omega]
    have h3 : m ∣ j+1+(k+3) := by rwa [show j+1+(k+3)=j+4+k by omega]
    have h4 : m ∣ j+(k+4) := by rwa [show j+(k+4)=j+4+k by omega]
    rw [D.term_reflect h2 h.periodicY,D.term_reflect h3 h.periodicW,
      D.term_reflect h1 h.periodicW,D.term_reflect h4 h.periodic,
      D.term_reflect h2 h.periodic,D.term_reflect h0 h.periodic]
    have he := congrArg star (h.two k)
    simp only [star_add,star_smul,star_inv₀,star_ofNat,star_zero] at he
    exact Eq.trans (by abel) he

end Strand
end Hepta.Diagram

