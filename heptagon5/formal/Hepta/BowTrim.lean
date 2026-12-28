module
public import Hepta.BowParam

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


variable {w : Box}

theorem least_abs {l h : ℤ} {t : ℝ} (ht : Within l h t) :
    (↑(max 0 (max l (-h))):ℝ)≤|t| *Dial.scale := by
  have hs := scale_pos
  rw [Int.cast_max,Int.cast_zero,Int.cast_max,Int.cast_neg,max_le_iff,max_le_iff]
  exact ⟨mul_nonneg (abs_nonneg _) hs.le,ht.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs.le),
    by linarith only [ht.2,mul_le_mul_of_nonneg_right (neg_le_abs t) hs.le]⟩

theorem start : B.job.start.Has B.angles := by
  have hm : (B.m:ℝ)≤2 := by exact_mod_cast (show B.m≤2 by rcases B.pose.chord.size with h|h <;> omega)
  unfold Job.start
  split
  next h =>
    obtain ⟨-,hr,hd,he,-⟩ := B.half h
    norm_num [Box.Has,Within,angles,fixed,Dial.scale,Dial.stride]
    repeat' first | constructor | linarith [B.pose.low,B.pose.high]
  next h =>
    have hn : B.special=false := by change ¬ B.special=true at h;simpa using h
    obtain ⟨hd,he,hr,hq,-⟩ := B.usual hn
    have ht := abs_lt.mp hr
    norm_num [Box.Has,Within,angles,fixed,Dial.scale,Dial.stride]
    repeat' first | constructor | linarith [le_abs_self B.q,neg_le_abs B.q]

theorem trim (hw : w.Has B.angles) : (w.trim B.job).Has B.angles := by
  unfold Box.trim
  split
  · exact hw
  next h =>
    have hn : B.special=false := by change ¬ B.special=true at h;simpa using h
    obtain ⟨-,_,hr,hq,-⟩ := B.usual hn
    have hs := scale_pos
    change Within _ _ B.d ∧ Within _ _ B.r ∧ Within _ _ B.q at hw
    obtain ⟨hd,hp,ht⟩ := hw
    have hl : (↑(max w.lo.d w.minR):ℝ)≤B.d*Dial.scale := by
      rw [Int.cast_max,max_le_iff]
      exact ⟨hd.1,(least_abs hp).trans (mul_le_mul_of_nonneg_right hr.le hs.le)⟩
    have hm : (↑(fixed (2*B.job.m)):ℝ)=(B.m:ℝ)/7*Dial.scale := by
      rw [exact_fixed,show B.job.m=B.m from rfl];push_cast;ring
    have hh : B.d*Dial.scale≤(↑(min w.hi.d (fixed (2*B.job.m)-w.minQ)):ℝ) := by
      rw [Int.cast_min,le_min_iff,Int.cast_sub,hm]
      exact ⟨hd.2,by unfold Box.minQ;linarith only [least_abs ht,mul_le_mul_of_nonneg_right hq hs.le]⟩
    dsimp only [angles]
    refine ⟨⟨hl,hh⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rw [Int.cast_max,max_le_iff,Int.cast_neg]
      exact ⟨hp.1,by linarith only [hh,mul_le_mul_of_nonneg_right (abs_lt.mp hr).1.le hs.le]⟩
    · rw [Int.cast_min,le_min_iff]
      exact ⟨hp.2,(mul_le_mul_of_nonneg_right (abs_lt.mp hr).2.le hs.le).trans hh⟩
    · rw [Int.cast_max,max_le_iff,Int.cast_sub,hm]
      exact ⟨ht.1,by linarith only [hl,mul_le_mul_of_nonneg_right (neg_le_abs B.q) hs.le,
        mul_le_mul_of_nonneg_right hq hs.le]⟩
    · rw [Int.cast_min,le_min_iff,Int.cast_sub,hm]
      exact ⟨ht.2,by linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self B.q) hs.le,
        mul_le_mul_of_nonneg_right hq hs.le]⟩

end Hepta.Mirror.Hub.Bar

