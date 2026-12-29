module
public import Hepta.HexForce

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


theorem component (hr : M.rev=true) (j) :
    M.F.component j false = (conj (M.u:ℂ))^j * M.waveSum j ∧
    M.F.component j true = (conj (M.u:ℂ))^j := by
  let e := ![M.T.x,M.T.y,M.T.z]
  have hs : Function.Surjective e := by
    intro i
    rcases M.T.cover i with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have h (b) : M.F.component j b =
      ∑ i, if (M.F.P (e i)).rev=b then (M.F.u (e i):ℂ)^j else 0 :=
    (Equiv.sum_comp (Equiv.ofBijective e (Finite.surjective_iff_bijective.mp hs))
      (fun i => if (M.F.P i).rev=b then (M.F.u i:ℂ)^j else 0)).symm
  have h₁ : conj (M.u:ℂ)=(M.F.u M.T.z:ℂ) := by
    rw [u,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),conj_conj]
  rw [h,h,h₁]
  unfold rev at hr
  simp [Fin.sum_univ_three,e,M.T.first,M.T.second,hr,M.T.left,M.T.right,waveSum,r,
    inv_eq_conj (Circle.norm_coe _),mul_pow]
  ring

theorem match_freq (hr : M.rev=true) : M.F.D.agrees j ↔ M.waveSum j=1 := by
  obtain ⟨hx,hy⟩ := M.component hr j
  rw [M.F.eq_parts,hx,hy]
  rw [mul_right_eq_self₀, or_iff_left (pow_ne_zero _ ((map_ne_zero conj).mpr (Circle.coe_ne_zero M.u)))]

theorem signal (hr : M.rev=true) (j) :
    M.waveSum j=1 ↔ j%6=1 ∨ j%6=5 := by
  have hu : ¬ M.F.unified := by
    intro h
    have := (h M.T.z).trans (h M.T.x).symm
    unfold rev at hr
    rw [hr,M.T.first] at this
    contradiction
  rw [← M.match_freq hr,M.F.agree_grid]
  simp [Frame.r,Frame.d,M.hh,hu]

theorem unique_signal (hr : M.rev=true) (hj : M.waveSum j=1) :
    1+conj (M.u:ℂ)^j≠0 := by
  have he := M.F.pivot (M.F.agree_singular ((M.match_freq hr).mpr hj))
  have ha := M.F.parts j true
  rw [swapConj_true,(M.component hr j).2] at ha
  rw [← ha]
  exact (map_ne_zero conj).mpr he

theorem no_extra (hr : M.rev=true) (hj : M.waveSum j≠1) :
    M.waveSum j+1+(M.u:ℂ)^j+conj (M.u:ℂ)^j≠0 := by
  intro he
  have hs : M.F.D.Sing j := by
    rw [M.F.singular,(M.component hr j).1,(M.component hr j).2,Frame.bal]
    have hs : conj (M.waveSum j) = M.waveSum j := by simp [waveSum,add_comm]
    rw [map_mul,hs,map_pow,conj_conj]
    have hh := M.mate j
    linear_combination (M.waveSum j-1)*he + ((M.waveSum j)^2-1)*hh
  have hu := M.F.rare_seven hs (mt (M.match_freq hr).mp hj)
  rw [M.hh] at hu
  exact (by decide : ¬7∣6) hu

theorem base (hr : M.rev=true) (j) (v : Duo) :
    M.D.term j 0 0 v false = (M.waveSum j+(M.u:ℂ)^j)*v false + (1+conj (M.u:ℂ)^j)*v true ∧
    M.D.term j 0 0 v true = (1+(M.u:ℂ)^j)*v false + (M.waveSum j+conj (M.u:ℂ)^j)*v true := by
  rw [M.row,M.row'];simp [hr,shared,trace,trace',waveSum];constructor <;> ring

theorem silent (hr : M.rev=true) {v : Duo} (hv : M.D.term j 0 0 v=0)
    (hj : ¬ (j%6=1 ∨ j%6=5)) : v=0 := by
  have hn := mt (M.signal hr j).mp hj
  have he := M.base_gap j v
  rw [hv,gap_zero,sign,ite_eq_left hr,← sub_eq_add_neg] at he
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hn))
  have hz := (M.base hr j v).1
  rw [hv,Pi.zero_apply,h] at hz
  have hu : v true=0 := by
    apply mul_left_cancel₀ (M.no_extra hr hn)
    linear_combination -hz
  funext b
  cases b <;> simp [h,hu]

theorem aligned (hr : M.rev=true) {v : Duo} (hv : M.D.term j 0 0 v=0) :
    v true= -(M.u:ℂ)^j*v false := by
  by_cases hj : M.waveSum j=1
  · apply mul_left_cancel₀ (M.unique_signal hr hj)
    have hz := (M.base hr j v).1
    rw [hv,Pi.zero_apply,hj] at hz
    linear_combination -hz + v false*M.mate j
  rw [M.silent hr hv (mt (M.signal hr j).mpr hj)]
  simp

end Hepta.Mirror.Hex

