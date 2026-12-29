module
public import Hepta.HexDiff

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


theorem atZero {v w y : Duo} (hs : M.Start 0 v w y) : gap v=0 := by
  have e : M.waveSum 0=2 := by norm_num [waveSum]
  exact (mul_eq_zero.mp hs.zeroes).resolve_left (by rw [e,sign];split <;> norm_num)

theorem atNeg {v w y : Duo} (hs : M.Start j v w y) (hj : j%6=3) : gap v=0 := by
  exact (mul_eq_zero.mp hs.zeroes).resolve_left (by rw [M.s_neg_two hj,sign];split <;> norm_num)

theorem realC : conj M.C=M.C := by
  cases hr : M.rev
  · obtain ⟨v,w,y,hs⟩ := M.fire (j:=21) (.inr ⟨by decide,⟨10,rfl⟩⟩)
    have he := M.atNeg hs (by decide)
    have hn := hs.nonzero he
    have hh := hs.first
    rw [M.s_neg_one (.inr (by decide)),sign,ite_eq_right (by simp [hr]),M.dir_gap hr,
      ← sub_eq_zero.mp he] at hh
    simp only [trace,trace',← map_pow (conj : ℂ →+* ℂ) (M.r:ℂ),M.turn_neg (by decide : 21%6=3),
      map_neg,map_one,pow_one] at hh
    apply mul_right_cancel₀ hn
    linear_combination -hh
  · obtain ⟨v,w,y,hs⟩ := M.fire (.inl rfl)
    have he := M.atZero hs
    have hn := hs.nonzero he
    have hh := hs.first
    rw [M.s_one (.inl (by decide)),sign,ite_eq_left hr,M.mix_gap hr,
      ← sub_eq_zero.mp he] at hh
    simp only [trace,trace',pow_zero,pow_one] at hh
    apply mul_right_cancel₀ hn
    linear_combination hh

theorem equal_pair (hr : M.rev=false) : M.A=M.B := by
  obtain ⟨v,w,y,hs⟩ := M.fire (j:=7) (.inr ⟨by decide,⟨3,rfl⟩⟩)
  have he : gap v=0 := by
    refine (mul_eq_zero.mp hs.zeroes).resolve_left ?_
    rw [M.s_one (.inl (by decide)),sign,hr];norm_num
  have hn := hs.nonzero he
  have hh := hs.first
  rw [M.s_neg_one (.inl (by decide)),sign,ite_eq_right (by simp [hr]),M.dir_gap hr,
    ← sub_eq_zero.mp he,M.realC] at hh
  simp only [trace,trace',← map_pow (conj : ℂ →+* ℂ) (M.r:ℂ),M.turn_one (by decide : 7%6=1),pow_one] at hh
  apply mul_right_cancel₀ M.dif
  apply mul_right_cancel₀ hn
  linear_combination hh

theorem mixed (h : M.A≠M.B) : M.rev=true :=
  by cases hr : M.rev;exact (h (M.equal_pair hr)).elim;rfl

theorem real_middle (hr : M.rev=true) (n j) (v : Duo) :
    gap (M.D.term j n 0 v) =
    (M.trace n j-M.C^n)*v false-(M.trace' n j-M.C^n)*v true := by
  rw [M.mix_gap hr,M.realC]

theorem axial {v w y : Duo} (hr : M.rev=true) (hs : M.Start j v w y)
    (hj : j%6=3) (ne : M.A≠M.B) : w=0 := by
  have h₀ := M.atNeg hs hj
  have hv := sub_eq_zero.mp h₀
  have h₁ := hs.first
  rw [M.s_neg_one (.inr (by omega)),sign,ite_eq_left hr,M.real_middle hr,hv] at h₁
  have hw : w false=w true := by
    simp only [trace,trace',← map_pow (conj : ℂ →+* ℂ) (M.r:ℂ),M.turn_neg hj,
      map_neg,map_one,pow_one,gap] at h₁
    linear_combination -h₁/2
  have h₂ := hs.second
  rw [M.s_one (.inr (by omega)),sign,ite_eq_left hr,M.real_middle hr,M.real_middle hr,hv,hw] at h₂
  simp only [trace,trace',← map_pow (conj : ℂ →+* ℂ) (M.r:ℂ),M.turn_neg hj,map_neg,map_one,
    M.turn_four (by omega : (j+1)%6=4),pow_one] at h₂
  have he : w true=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    apply mul_left_cancel₀ M.dif
    linear_combination -h₂
  funext b
  cases b <;> simp [hw,he]

theorem condition (hj : j%6=3) (ho : Odd j) (hd : 7∣j) (ne : M.A≠M.B) :
    M.A+M.B-M.C = (M.u:ℂ)^j*M.a + conj (M.u:ℂ)^j*conj M.a := by
  have hr := M.mixed ne
  obtain ⟨v,w,y,hs⟩ := M.fire (.inr ⟨hd,ho⟩)
  have he := M.atNeg hs hj
  have hv := hs.nonzero he
  have h₁ := congrFun hs.one false
  rw [Pi.add_apply,M.axial hr hs hj ne,M.row,M.row,← sub_eq_zero.mp he] at h₁
  simp only [trace,shared,hr,ite_true,← sub_eq_zero.mp he,map_neg,map_one,M.realC,Pi.zero_apply,mul_zero,zero_add,pow_zero,pow_one,
    ← map_pow (conj : ℂ →+* ℂ) (M.r:ℂ),M.turn_neg hj] at h₁
  apply mul_right_cancel₀ hv
  linear_combination -h₁

end Hepta.Mirror.Hex

