module
public import Hepta.SunCast
public import Hepta.SunTable

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


open Sun
namespace Normal
variable (a : M.Normal x y) (hc : 0<M.c) (v : Germ M.L 1) {s : ℝ}


theorem apply_table (hn : ¬M.E 64 0) {R : List Row} {T : List Target}
    (tab : Sun.Checked R T) (rows : ∀ t, Satisfies ⟨x,y,t⟩ R) :
    ∃ t, M.Strip t ∧ ∃ u∈T, Target.trueAt ⟨x,y,t⟩ (a.peak hc v) u := by
  obtain ⟨z,hz⟩ := strip_of hc hn
  let D := a.peak hc v
  obtain ⟨i,hi,he⟩ : ∃ i, i<3 ∧ D.q (supply origin false i)=1 := by
    rcases D.split origin D.root false with h|h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    exact ⟨2,by decide,h⟩
  obtain ⟨k,hk⟩ := a.fits_peak hc v hn hz _ he
  have ht := hz.offset k
  have hm : Sun.Fits ⟨x,y,z+k⟩ (supply origin false i) 0 := by
    simpa only [Sun.Fits,coord,Int.cast_zero,sub_zero,sub_add_eq_sub_sub] using hk
  exact ⟨_,ht,(a.world hc v hn ht).conclude (tab i hi) he hm ⟨a.xp,a.xy,a.bounded⟩ (rows _)⟩

theorem second_table (hn : ¬M.E 64 0) {R : List Row} {u : Target}
    (tab : Sun.Checked R [u]) (rows : ∀ t, Satisfies ⟨x,y,t⟩ R) :
    ∃ t, M.Strip t ∧ Satisfies ⟨x,y,t⟩ u.rows ∧ (a.peak hc v).picked u.need := by
  obtain ⟨t,ht,q,hq,he⟩ := a.apply_table hc v hn tab rows
  obtain rfl := List.mem_singleton.mp hq
  exact ⟨_,ht,he⟩

def RingData (x y s : ℝ) (D : Play.Lamps) :=
  (5/14<x ∧ 4/7<y ∧ -(1/7)<s ∧ s<1/7 ∧ D.q ⟨⟨0,0⟩,true⟩=1) ∨
  (13/84<x ∧ x<15/84 ∧ 55/84<y ∧ y<57/84 ∧ 0<s+y ∧ s+y<1/7 ∧ D.q ⟨⟨0,-1⟩,false⟩=1) ∨
  (x+y=1/2 ∧ 1/7≤x ∧ x≤1/6 ∧ 2*x-2/7<s ∧ s+x<3/14 ∧ D.q ⟨⟨-1,0⟩,false⟩=1) ∨
  (y=2*x+1/2 ∧ 1/7≤x ∧ x≤2/7 ∧ -(3/14)<s+x ∧ s+x<0 ∧ D.q ⟨⟨-1,0⟩,false⟩=1) ∨
  (x=2*y-3/2 ∧ 5/7≤y ∧ y≤6/7 ∧ 0<s+y ∧ s+y<3/14 ∧ D.q ⟨⟨0,-1⟩,false⟩=1)

theorem extracted (hn : ¬M.E 64 0) : ∃ t, M.Strip t ∧ RingData x y t (a.peak hc v) := by
  obtain ⟨t,ht,q,hq,hz,he⟩ := a.apply_table hc v hn tableG (by simp [Satisfies])
  simp only [results,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,ht,.inl ?_⟩
    simp [Sun.wide,Satisfies,Row.ok,Row.eval] at hz
    exact ⟨by linarith,by linarith,by linarith,by linarith,he _ (by simp [Sun.wide])⟩
  · refine ⟨_,ht,.inr (.inl ?_)⟩
    simp [Sun.six,Satisfies,Row.ok,Row.eval] at hz
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
      he _ (by simp [Sun.six])⟩
  · simp [lineH,Satisfies,Row.ok,Row.eval] at hz
    obtain ⟨b,hb,hr,hf⟩ := a.second_table hc v hn tableH (by
      intro b
      simp [lineH,Satisfies,Row.ok,Row.eval]
      exact hz)
    refine ⟨_,hb,.inr (.inr (.inl ?_))⟩
    simp [Sun.half,Satisfies,Row.ok,Row.eval] at hr
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,
      hf _ (by simp [Sun.half])⟩
  · simp [lineX,Satisfies,Row.ok,Row.eval] at hz
    obtain ⟨b,hb,hr,hf⟩ := a.second_table hc v hn tableX (by
      intro b
      simp [lineX,Satisfies,Row.ok,Row.eval]
      exact hz)
    refine ⟨_,hb,.inr (.inr (.inr (.inl ?_)))⟩
    simp [Sun.west,Satisfies,Row.ok,Row.eval] at hr
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,
      hf _ (by simp [Sun.west])⟩
  · simp [lineY,Satisfies,Row.ok,Row.eval] at hz
    obtain ⟨b,hb,hr,hf⟩ := a.second_table hc v hn tableY (by
      intro b
      simp [lineY,Satisfies,Row.ok,Row.eval]
      exact hz)
    refine ⟨_,hb,.inr (.inr (.inr (.inr ?_)))⟩
    simp [Sun.east,Satisfies,Row.ok,Row.eval] at hr
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,
      hf _ (by simp [Sun.east])⟩

end Normal
end Hepta.Mirror.Hub

