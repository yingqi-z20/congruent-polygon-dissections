module
public import Hepta.FineTrace
public import Hepta.FineScript
public import Hepta.ArcPlan

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

def check (b : Bits) (n : ℕ) (q : Sheet) := decide (q.proof.a≤16) && accept b n q.proof.script

def bands (s : Setup) (q : Sheet) (o : Observation) : List Band :=
  let r := Rope.site s q.proof.i q.proof.a o
  if o.side=0 then (List.range 7).map fun k => (r.band q.seg k).flip
  else [r.band q.seg (o.side-1)]

def region (s : Setup) (q : Sheet) : Arc.Region :=
  ⟨q.seg,(q.proof.script.needs .origin).flatMap (bands s q)⟩

variable {L : Layout 7} {s : Setup} {F : Fan L s.n} {t : Param} {x : ℝ}
    (f : Actual s F t x) {w : Box} (hw : w.has t) {q : Sheet}
include f hw

theorem observe (hx : q.seg.contains x) (ha : q.proof.a≤16)
    (z : Germ L (Plane.seed ρ q.proof.i q.proof.a)) (o : Observation)
    (h : ∀ v ∈ bands s q o, v.check q.seg w) :
    o.Valid (F.states z) := by
  let r := Rope.site s q.proof.i q.proof.a o
  let g := F.site (F.walk o.path) o.k false
  let a := Plane.seed ρ q.proof.i q.proof.a
  have he : r.val t x = g a := Rope.site_ok f _ _ _
  have ht (k) := Rope.test_ok f.box q.seg r (Rope.site_valid _ _ _ ha _) k
  have hu (k) : r.test t k x = ((ρ^(6*k+3)*g a).re-(ρ^3).re)*((H:ℝ)*16) := by
    rw [Rope.test_eq,he]
  have hpos : 0 < (H:ℝ)*16 := mul_pos Hpos (by norm_num)
  rw [F.view]
  change z.mother g ↔ o.side=0
  unfold bands at h
  split at h
  · rename_i hh
    refine iff_of_true (z.in_of g ?_) hh
    apply main.inside
    intro k
    have hs := Band.positive (Band.minus (ht k.val)) hw hx
      (h _ (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩))
    rw [hu] at hs
    exact sub_neg.mp (neg_of_mul_neg_left (neg_pos.mp hs) hpos.le)
  · rename_i hh
    refine iff_of_false (fun hz => ?_) hh
    have hs := Band.positive (ht (o.side-1)) hw hx (h _ (List.mem_cons_self ..))
    rw [hu] at hs
    exact (main.cap (z.weak g hz) (o.side-1)).not_gt
      (sub_pos.mp (pos_of_mul_pos_left hs hpos.le))

theorem exclude {b : Bits} (ht : Valid s.n b) {u : Segment} (hx : u.contains x)
    (hq : check b s.n q) (hp : (region s q).check w u) : False := by
  rw [Arc.Region.check,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hu : q.seg=u := hp.1
  subst u
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hq
  obtain ⟨z⟩ := Germ.exists_germ L (Plane.seed_mem main q.proof.i q.proof.a hq.1)
  apply Fine.sound ht (F.world z) hq.2
  intro o ho
  exact observe f hw hx hq.1 z o
    (fun v hv => List.all_eq_true.mp hp.2 v (List.mem_flatMap.mpr ⟨o,ho,hv⟩))

end Hepta.Fine


