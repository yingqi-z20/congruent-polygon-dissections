module
public import Hepta.Anchor42

@[expose] public section
noncomputable section
namespace Hepta.Q42

variable {g : Fin 5 → Placement} {b f : Bool} {n : Names g b f}
    {D : Diagram g 42} {z : ℂ} {v : Type42} {p q : Fin 5}

theorem residue6 (hz : IsPrimitiveRoot z 6) {a b : ℕ} (h : z^a = z^b) :
    a%6 = b%6 := by
  apply hz.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rwa [pow_mod_eq hz.pow_eq_one,pow_mod_eq hz.pow_eq_one]

theorem opposite {w : Word} (s : Spelling n D z w) (i) :
    z ^ (42 - w.atSlot i) = (z ^ w.atSlot i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,Nat.sub_add_cancel (s.small.bound _).le,s.prim.pow_eq_one]

theorem select_digit (s : Spelling n D z v.w) (h : OrderPhase D z v.k v.t)
    (ha : D.axis^42 = 1) (p) :
    ∃ l : Fin 6, ((D.axis:ℂ) * z^v.w.atSlot p)^7 = (z^7)^l.val ∧
      v.k * (v.t + v.w.atSlot p) % 6 = v.k*l.val % 6 := by
  let u := (D.axis:ℂ) * z^v.w.atSlot p
  have hu : (u^7)^6 = 1 := by
    have h' : (D.axis:ℂ)^42 = 1 := by rw [← Circle.coe_pow,ha,Circle.coe_one]
    rw [← pow_mul,show 7 * 6 = 42 from rfl]
    unfold u
    rw [mul_pow,h',one_mul,← pow_mul,mul_comm _ 42,pow_mul,s.prim.pow_eq_one,one_pow]
  obtain ⟨l,hl,he⟩ := s.sixth.eq_pow_of_pow_eq_one hu
  refine ⟨⟨l,hl⟩,he.symm,residue6 s.sixth ?_⟩
  change _ = (z^7)^(v.k*l)
  rw [mul_comm v.k l,pow_mul _ l,he,← pow_mul u,mul_comm 7 v.k]
  unfold u
  rw [mul_pow,h, mul_add,pow_add]
  congr 1
  rw [← pow_mul,← pow_mul]
  ring_nf

theorem choice_digit (s : Spelling n D z v.w) (h : OrderPhase D z v.k v.t)
    (ha : D.axis^42 = 1) (ho : ordered f p q)
    (ht : link (g (n.e p)) (g (n.e q)) 1 ^ 7 = 1) :
    ∃ l : Fin 6, qualifies f v p q l ∧
      ((D.axis:ℂ) * z^v.w.atSlot p)^7 = (z^other f v.w p q l.val)^7 := by
  obtain ⟨l,he,hh⟩ := select_digit s h ha p
  rw [s.link_exp,one_pow,mul_one] at ht
  refine ⟨l,⟨ho,hh,?_⟩,?_⟩
  · split
    next hy =>
      rw [ite_eq_left hy,mul_pow,he,← pow_mul,mul_comm _ 7,pow_mul,← pow_add] at ht
      exact Nat.mod_eq_zero_of_dvd ((s.sixth.pow_eq_one_iff_dvd _).mp ht)
    next hy =>
      rw [ite_eq_right hy,← div_eq_mul_inv,div_pow,div_eq_one_iff_eq
        (pow_ne_zero _ (pow_ne_zero _ (s.prim.ne_zero (by decide))))] at ht
      rw [← pow_mul,← pow_mul,mul_comm _ 7,mul_comm (v.w.atSlot p) 7,pow_mul,pow_mul] at ht
      exact residue6 s.sixth ht
  · unfold other
    split
    next hy =>
      rw [ite_eq_left hy,mul_pow] at ht
      rw [opposite s,inv_pow]
      apply eq_inv_of_mul_eq_one_left
      exact (mul_comm _ _).trans ht
    next =>
      rw [he,← pow_mul,← pow_mul,mul_comm 7]

theorem seventh_twist {u y : ℂ} (hu : u ≠ 0) (h : u^7 = y^7) :
    ∃ x : Circle, x^7 = 1 ∧ u * (x:ℂ)^2 = y := by
  let a := y/u
  have ha : a^7 = 1 := by rw [show a = _ from rfl, div_pow,← h,div_self (pow_ne_zero _ hu)]
  have hh : (a^4)^7 = 1 := by rw [← pow_mul,mul_comm,pow_mul,ha,one_pow]
  let x : Circle := ⟨a^4,by
    change a^4 ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact crown_unit (by decide : 0 < 7) (norm_one (α:=ℂ)) (by
      change (a^4)^7 = (1:ℂ)^7
      rw [hh,one_pow])⟩
  refine ⟨x,Circle.ext (by rw [Circle.coe_pow,Circle.coe_one]; exact hh),?_⟩
  change u * (a^4)^2 = y
  rw [← pow_mul,show 4*2 = 7+1 from rfl,pow_succ,ha,one_mul,mul_comm]
  exact div_mul_cancel₀ y hu

theorem adjust_angle (s : Spelling n D z v.w) (h : OrderPhase D z v.k v.t)
    (ha : D.axis^42 = 1) (ho : ordered f p q)
    (ht : link (g (n.e p)) (g (n.e q)) 1 ^ 7 = 1) :
    ∃ (l : Fin 6) (x : Circle), qualifies f v p q l ∧ x^7 = 1 ∧ ∀ i,
      link (g (n.e p)) (g (n.e i)) x = z ^ (entry f v.w p q l.val i).angle := by
  obtain ⟨l,hq,hy⟩ := choice_digit s h ha ho ht
  obtain ⟨x,hx,he⟩ := seventh_twist
    (mul_ne_zero (Circle.coe_ne_zero _) (pow_ne_zero _ (s.prim.ne_zero (by decide)))) hy
  refine ⟨l,x,hq,hx,fun i => ?_⟩
  simp only [s.link_exp,he,entry,pow_mod_eq s.prim.pow_eq_one,pow_add]
  split
  · rfl
  · rw [opposite s]

end Hepta.Q42

