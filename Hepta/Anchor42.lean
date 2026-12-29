module
public import Hepta.Run42

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Function Complex
open scoped ComplexConjugate

def link (a b : Placement) (x : ℂ) :=
  if a.rev ^^ b.rev then (b.u:ℂ)*a.u*x^2 else (b.u:ℂ)/a.u

variable {g : Fin 5 → Placement} {L : Layout 7}

theorem delta (he : ∀ i z, (g i).atPt z = L.f i z) (i j) (x : Circle) (z) :
    (x:ℂ) * L.f j z = (x:ℂ) * L.f j (L.center i) +
      link (g i) (g j) x * swapConj ((g i).rev ^^ (g j).rev) ((x:ℂ) * L.f i z) := by
  have hd (k) : L.f k z - L.f k (L.center i) =
      (g k).u * swapConj (g k).rev (z-L.center i) := by
    simp [← he,Placement.atPt,swapConj]
    split <;> simp [mul_sub]
  have hi := hd i
  rw [show L.f i (L.center i) = 0 from (L.f i).apply_symm_apply 0, sub_zero] at hi
  rw [← sub_eq_iff_eq_add',← mul_sub,hd j,hi]
  have hv := Circle.coe_ne_zero (g i).u
  have hx := Circle.coe_ne_zero x
  cases hr : (g i).rev <;> cases ht : (g j).rev <;>
    simp [link,hr,ht,← inv_eq_conj (Circle.norm_coe x),← inv_eq_conj (Circle.norm_coe (g i).u)] <;>
    field_simp

variable {b f : Bool} (n : Names g b f)

theorem slotSign (i) : (g (n.e i)).rev = (b ^^ minority f i) := by
  fin_cases i
  · exact n.first.trans (by simp [minority])
  · exact n.second.trans (by simp [minority])
  · exact n.third.trans (by simp [minority])
  · exact n.fourth.trans (by simp [minority])
  · exact n.fifth.trans (by cases f <;> simp [minority])

theorem sign_diff (p i) : ((g (n.e p)).rev ^^ (g (n.e i)).rev) = relative f p i := by
  rw [slotSign n,slotSign n,relative]
  cases b <;> cases minority f p <;> cases minority f i <;> rfl

theorem choose_ordered (p q : Fin 5) (h : p ≠ q) :
    ordered f p q ∨ ordered f q p := by
  unfold ordered relative
  cases minority f p <;> cases minority f q <;> simp [lt_or_gt_of_ne h]

theorem pointed (he : ∀ i z, (g i).atPt z = L.f i z) :
    ∃ p q, p ≠ q ∧ ordered f p q ∧ L.center (n.e p) = L.center (n.e q) ∧
      Q42.link (g (n.e p)) (g (n.e q)) 1 ^ 7 = 1 := by
  by_contra hn
  apply Layout.force 7 (by decide) L
  intro i j z _ hc hi hj
  by_contra hij
  have good (p q : Fin 5) (hne : p ≠ q) (h : L.center (n.e p) = L.center (n.e q))
      (h₁ : L.f (n.e p) z ∈ crown 7 1) (h₂ : L.f (n.e q) z ∈ crown 7 1) :
      ¬ordered f p q := by
    intro ho
    apply hn
    refine ⟨p,q,hne,ho,h,?_⟩
    have heq := delta he (n.e p) (n.e q) 1 z
    rw [h,show L.f (n.e q) (L.center (n.e q)) = 0 from (L.f (n.e q)).apply_symm_apply 0,
      Circle.coe_one,one_mul,mul_zero,zero_add,one_mul] at heq
    have ha : L.f (n.e p) z ^ 7 = 1 := Eq.trans h₁ (one_pow _)
    have hb : L.f (n.e q) z ^ 7 = 1 := Eq.trans h₂ (one_pow _)
    rw [heq,mul_pow] at hb
    unfold swapConj at hb
    split at hb <;> simpa [← map_pow,ha] using hb
  obtain ⟨p,rfl⟩ := n.e.surjective i
  obtain ⟨q,rfl⟩ := n.e.surjective j
  have hne : p ≠ q := fun hp => hij (congrArg n.e hp)
  exact (choose_ordered p q hne (f:=f)).elim (good p q hne hc hi hj) (good q p hne.symm hc.symm hj hi)

variable {n} {D : Diagram g 42} {z : ℂ} {w : Word} (s : Spelling n D z w)

include s in
theorem Spelling.coeff_exp (i) :
    ((g (n.e i)).u:ℂ) = z ^ w.atSlot i * D.origin (g (n.e i)).rev := by
  have h := s.val i
  unfold Diagram.values at h
  rw [Diagram.coeff_val,Circle.coe_div] at h
  exact (div_eq_iff (Circle.coe_ne_zero _)).mp h

include s in
theorem Spelling.link_exp (p i) (x : ℂ) :
    Q42.link (g (n.e p)) (g (n.e i)) x = z ^ w.atSlot i *
      (if relative f p i then (D.axis:ℂ) * z ^ w.atSlot p * x^2 else (z ^ w.atSlot p)⁻¹) := by
  rw [Q42.link,sign_diff n,s.coeff_exp i,s.coeff_exp p]
  split
  next hr =>
    have h : D.axis = D.origin (g (n.e i)).rev * D.origin (g (n.e p)).rev := by
      rw [← sign_diff n] at hr
      unfold Diagram.axis
      generalize (g (n.e i)).rev = d at *
      generalize (g (n.e p)).rev = e at *
      cases d <;> cases e <;> simp [mul_comm] at hr ⊢
    rw [h,Circle.coe_mul]; ring
  next hr =>
    have h : (g (n.e i)).rev = (g (n.e p)).rev := by
      rw [← sign_diff n] at hr
      generalize (g (n.e i)).rev = d at *
      generalize (g (n.e p)).rev = e at *
      cases d <;> cases e <;> simp at hr ⊢
    rw [h, mul_div_mul_right _ _ (Circle.coe_ne_zero _),div_eq_mul_inv]

end Hepta.Q42

