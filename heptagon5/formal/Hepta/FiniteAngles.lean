module
public import Hepta.MirrorGrades
public import Hepta.Normalize
public import Hepta.SevenDivides

@[expose] public section
noncomputable section
namespace Hepta
open Complex Finset
open scoped ComplexConjugate

theorem Placement.relative {g h : Placement} {t : ℂ} {u : Circle}
    (he : ∀ z, h.atPt z = t + u * g.atPt z) :
    h.rev = g.rev ∧ h.u = u * g.u := by
  have h₀ : h.t = t + u * g.t := by simpa [atPt] using he 0
  have hl (z : ℂ) : (h.u:ℂ) * (if h.rev then conj z else z) =
      ((u*g.u:Circle):ℂ) * (if g.rev then conj z else z) := by
    apply add_left_cancel (a := h.t)
    have eq := he z
    rw [atPt,atPt,mul_add,← add_assoc,← h₀,← mul_assoc,← Circle.coe_mul] at eq
    exact eq
  have hu : h.u = u*g.u := Circle.ext (by simpa using hl 1)
  refine ⟨?_,hu⟩
  have hI := hl I
  rw [← hu] at hI
  have e := mul_left_cancel₀ (Circle.coe_ne_zero _) hI
  have hn : I ≠ -I := fun h => I_ne_zero (self_eq_neg.mp h)
  cases ha : h.rev <;> cases hb : g.rev <;> simp [ha,hb,hn,Ne.symm hn] at e ⊢

namespace Layout

variable {L : Layout 7} {g : Fin 5 → Placement}

def ratio (g : Fin 5 → Placement) (v : Fin 5 × Fin 5) : Circle :=
  if (g v.1).rev = (g v.2).rev then (g v.2).u / (g v.1).u else 1

theorem common_power {ι : Type*} [Fintype ι] (f : ι → Circle) (h : ∀ i, IsOfFinOrder (f i)) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, (f i)^m = 1 := by
  refine ⟨∏ i, orderOf (f i),prod_pos (fun i _ => (h i).orderOf_pos),fun i => ?_⟩
  exact orderOf_dvd_iff_pow_eq_one.mp (dvd_prod_of_mem (fun j => orderOf (f j)) (mem_univ i))

theorem period_of_grades (he : ∀ i z, (g i).atPt z = L.f i z)
    (hd : ∀ d : Rate, Gr.constantGrades g d) :
    ∃ m : ℕ, 0 < m ∧ L.Period m := by
  have ht (v) : IsOfFinOrder (ratio g v) := by
    apply Rate.finite_iff.mpr
    intro d
    unfold ratio
    split
    · next h => rw [d.div,hd d _ _ h,sub_self]
    · exact d.one
  obtain ⟨m,hm,hpow⟩ := common_power (ratio g) ht
  refine ⟨m,hm,?_⟩
  intro i j t u h
  have hp (z) : (g j).atPt z = t + u * (g i).atPt z := by rw [he,he,h]
  obtain ⟨hr,hu⟩ := Placement.relative hp
  have hv : ratio g (i,j) = u := by simp [ratio,hr,hu]
  rw [← hv]
  exact hpow (i,j)

theorem rotation_period (hr : L.HasRotation) : ∃ m, 0 < m ∧ L.Period m := by
  obtain ⟨i,j,a,hij,ha,_,hf⟩ := hr
  obtain ⟨g,hg,he⟩ := L.exact_form
  have hh (z) : (g j).atPt z = 0 + a * (g i).atPt z := by
    rw [he,he]
    simpa [rel] using hf (L.f i z)
  obtain ⟨hs,hu⟩ := Placement.relative hh
  have h₇ : (g j).u ^ 7 = (g i).u ^ 7 := by rw [hu,mul_pow,ha,one_mul]
  exact period_of_grades he (Gr.rotation_uniform hg hij.symm hs h₇)

theorem mirror_period (hr : L.HasReflection) : ∃ m, 0 < m ∧ L.Period m := by
  obtain ⟨L',hp,h₀,h₁⟩ := normalize_pair hr
  obtain ⟨q,hq,he,_⟩ := normalized_pack h₀ h₁
  have hh (i) (z) : (Mirror.pack q i).atPt z = L'.f i z := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [Placement.atPt,Mirror.one,h₀]
    · rw [show (0 : Fin 4).succ = 1 from rfl,Mirror.pack_one,h₁]
      simp [Mirror.flip,Placement.atPt]
    · rw [Mirror.pack_more,he]
  obtain ⟨m,hm,ht⟩ := period_of_grades hh (Gr.mirror_uniform hq)
  exact ⟨m,hm,(hp m).mpr ht⟩

/-- All orientation-preserving relative linear parts have a common
positive exponent, including in the exceptional case of seven sides. -/
theorem finite_angles (L : Layout 7) : ∃ m, 0 < m ∧ L.Period m :=
  (L.partner (by decide)).elim rotation_period mirror_period

open Classical

noncomputable def turnOrder (L : Layout 7) : ℕ := Nat.find L.finite_angles

theorem order_pos (L : Layout 7) : 0 < L.turnOrder := (Nat.find_spec L.finite_angles).1
theorem period_order (L : Layout 7) : L.Period L.turnOrder := (Nat.find_spec L.finite_angles).2
theorem order_le (L : Layout 7) {m} (hm : 0 < m) (h : L.Period m) : L.turnOrder ≤ m :=
  Nat.find_min' L.finite_angles ⟨hm,h⟩

theorem seven_dvd_order (L : Layout 7) : 7 ∣ L.turnOrder := L.period_order.seven_dvd

end Layout
end Hepta
