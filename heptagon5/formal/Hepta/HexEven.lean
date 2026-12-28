module
public import Hepta.HexCalc

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


theorem tapped (ne : M.A≠M.B) {v : Duo} (hv : M.D.term j 0 0 v=0)
    (p q : ℕ) (he : p+q=1) :
    M.D.term j p q v false=(M.trace 1 j-M.C*(M.u:ℂ)^j)*v false ∧
    M.D.term j p q v true=(M.C-M.trace' 1 j*(M.u:ℂ)^j)*v false := by
  rw [M.row,M.row',M.aligned (M.mixed ne) hv,he,ite_eq_left (M.mixed ne),
    ite_eq_left (M.mixed ne),M.realC,← pow_add,he,pow_one]
  have hh : ∀ u, M.shared j p q u=0 := by
    intro u
    rcases (by omega : p=1 ∧ q=0 ∨ p=0 ∧ q=1) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [shared,M.anchored ne]
  rw [hh]
  constructor <;> ring

theorem gap_early (ne : M.A≠M.B) (hk : k%6=4) (w : Duo) :
    gap (M.D.term k 1 0 w) =
      -3/2*(M.C+M.d)*w false+3/2*(M.C-M.d)*w true := by
  rw [M.diffEq ne,trace,trace',← map_pow,M.turn_four hk,map_neg]
  norm_num
  linear_combination -(w false)*M.q_half ne + (w true)*M.p_half ne

theorem gap_late (ne : M.A≠M.B) (hk : k%6=2) (w : Duo) :
    gap (M.D.term k 0 1 w) =
      -3/2*(M.C+ -M.d)*w false+3/2*(M.C- -M.d)*w true := by
  rw [M.diffEq ne,trace,trace',← map_pow,M.turn_two hk,map_neg,conj_conj]
  norm_num
  linear_combination -(w false)*M.p_half ne + (w true)*M.q_half ne

def MidEq (C d z s t X : ℂ) (w : Duo) :=
    (-1+s)*w false+(1+t)*w true+((C-3*d)/2-C*z)*X=0 ∧
    (1+s)*w false+(-1+t)*w true+(C-(C+3*d)/2*z)*X=0

theorem solveMid (ne : M.A≠M.B) (hk : k%6=2 ∨ k%6=4) {v w : Duo}
    (hv : M.D.term j 0 0 v=0) {p q} (he : p+q=1)
    (hm : M.D.term k 0 0 w + M.D.term j p q v=0) {d}
    (hp : M.trace 1 j=(M.C-3*d)/2) (hq : M.trace' 1 j=(M.C+3*d)/2) :
    MidEq M.C d ((M.u:ℂ)^j) ((M.u:ℂ)^k) (conj (M.u:ℂ)^k) (v false) w := by
  have h₁ := congrFun hm false
  have h₂ := congrFun hm true
  obtain ⟨a,b⟩ := M.base (M.mixed ne) k w
  obtain ⟨c,d'⟩ := M.tapped ne hv p q he
  rw [Pi.add_apply,Pi.zero_apply,a,c,hp,M.s_neg_one hk] at h₁
  rw [Pi.add_apply,Pi.zero_apply,b,d',hq,M.s_neg_one hk] at h₂
  exact ⟨h₁,h₂⟩

theorem mid_infer {u z s t X R C d : ℂ} {w : Duo} (hs : s*u=z) (ht : t*z=u)
    (e : MidEq C d z s t X w)
    (h : -3/2*(C+d)*w false+3/2*(C-d)*w true+(-3/4*((C+d)^2+(C-d)^2*z)*X)
      + (2:ℂ)⁻¹*(-3/4*R)=0) :
    line C d u z*X+(z^2+u^2)*R=0 := line_infer hs ht e.1 e.2 h

end Hepta.Mirror.Hex

