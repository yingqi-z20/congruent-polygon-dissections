module
public import Hepta.TriadFan
public import Hepta.EncodePanel
public import Hepta.Reject42

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


open Q42 Pack
structure Recipe where
  e : Fin 5 → Fin 5
  k : ℕ
  s : ℕ

def Recipe.ok (r : Recipe) (w : Run) := decide (
    (∀ a b, r.e a = r.e b → a=b) ∧ 42 ∣ r.k*7 ∧ w.atIndex (r.e 1) = ⟨true,0⟩ ∧
    w.atIndex (r.e 0) = ⟨false,(41*(2*r.k)+0)%42⟩ ∧
    w.atIndex (r.e 2) = ⟨false,(41*(2*r.k)+r.s)%42⟩ ∧
    w.atIndex (r.e 3) = ⟨false,(41*(2*r.k)+(r.s+14))%42⟩ ∧
    w.atIndex (r.e 4) = ⟨false,(41*(2*r.k)+(r.s+14*2))%42⟩)

theorem reject {w : Run} (r : Recipe) (hr : r.ok w) : Blocked w := by
  intro L z h
  rw [Recipe.ok,decide_eq_true_eq] at hr
  obtain ⟨hi,hk,hp,h₀,h₂,h₃,h₄⟩ := hr
  let e := Equiv.ofBijective r.e (Finite.injective_iff_bijective.mp (show Function.Injective r.e from
    fun a b => hi a b))
  have hz (t : ℕ) : ‖z^t‖=1 := by rw [norm_pow,h.prim.norm'_eq_one (by decide),one_pow]
  let φ (t : ℕ) : Circle := ⟨z^t,by change z^t ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using hz t⟩
  have hx : (φ r.k)^7=1 := by
    apply Subtype.ext
    rw [Circle.coe_pow,Circle.coe_one]
    change (z^r.k)^7=1
    rw [← pow_mul,h.prim.pow_eq_one_iff_dvd]
    exact hk
  let T := L.reindexTurn e hx
  let H := (T.f 1).trans (Petal.mirror true)
  let V := T.rebase H
  have hT (i x) : T.f i x = z^r.k * L.f (r.e i) x := rfl
  have hV (i x) : V.f i (H x) = T.f i x := by
    change T.f i (H.symm (H x)) = _
    rw [IsometryEquiv.symm_apply_apply]
  have sign (x) : H x = conj (T.f 1 0)+conj (z^r.k)*x := by
    change conj (T.f 1 x) = _
    rw [hT,hT,h.form _ x,hp]
    simp; ring
  have move {i : Fin 5} {d : ℕ}
      (he : w.atIndex (r.e i) = ⟨false,(41*(2*r.k)+d)%42⟩) (x : ℂ) :
      V.f i x = V.f i 0 + z^d*x := by
    have hu : z^r.k * conj (z^r.k) = 1 := by rw [mul_conj',hz]; norm_num
    have aux (y) : V.f i y = T.f i 0-z^d * conj (T.f 1 0)+z^d*y := by
      obtain ⟨y,rfl⟩ := H.surjective y
      rw [hV,sign,hT,hT i 0,h.form (r.e i) y,he]
      simp only [swapConj_false,pow_mod_eq h.prim.pow_eq_one,pow_add,invert_pow h.prim,
        two_mul,pow_add,map_mul]
      linear_combination conj (z^r.k)*z^d*y*hu
    rw [aux x,aux 0]; ring
  have ho : (z^r.s)^42=1 := by rw [← pow_mul,mul_comm,pow_mul,h.prim.pow_eq_one,one_pow]
  let M : Model := ⟨φ r.s,φ 14,h.prim.pow (by decide) (by decide),
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨42,by decide,ho⟩).pow,V.f 0 0,V.f 2 0,V.f 3 0,V.f 4 0⟩
  have ht : M.Fits V := by
    intro i x
    fin_cases i
    · change V.f 0 0 + 1 * x = V.f 0 x
      rw [move h₀ x,pow_zero]
    · obtain ⟨y,rfl⟩ := H.surjective x
      change 0 + (1:ℂ) * conj (conj (T.f 1 y)) = V.f 1 (H y)
      rw [hV,starRingEnd_self_apply,one_mul,zero_add]
    · exact (move h₂ x).symm
    · change V.f 3 0 + ((φ r.s*φ 14:Circle):ℂ)*x = V.f 3 x
      rw [move h₃ x,Circle.coe_mul,pow_add]
    · change V.f 4 0 + ((φ r.s*(φ 14)^2:Circle):ℂ)*x = V.f 4 x
      rw [move h₄ x,Circle.coe_mul,Circle.coe_pow,pow_add,pow_mul]
  exact ht.impossible ho

end Hepta.Triad

