module
public import Hepta.ArcTrace

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


structure Sheet where
  seg : Segment
  proof : Witness

structure Region where
  seg : Segment
  faces : List Band

def Region.check (w : Box) (u : Segment) (v : Region) :=
  decide (v.seg=u) && v.faces.all (Band.check u w)

namespace Sheet

def check (s : Setup) (q : Sheet) := q.proof.check s

def bands (s : Setup) (q : Sheet) (o : Observation) : List Band :=
  let r := Rope.site s q.proof.i q.proof.a o
  if o.side=0 then (List.range 7).map fun k => (r.band q.seg k).flip
  else [r.band q.seg (o.side-1)]

def region (s : Setup) (q : Sheet) : Region :=
  ⟨q.seg,(q.proof.script.needs .origin).flatMap (q.bands s)⟩

variable {L : Layout 7} {s : Setup} {F : Fan L s.n} {t : Param} {x : ℝ}
    (f : Actual s F ρ t x) {w : Box} (hw : w.has t) {q : Sheet}
include f hw

theorem sound (hx : q.seg.contains x) (ha : q.proof.a≤16)
    (z : Germ L (Plane.seed ρ q.proof.i q.proof.a)) (o : Observation)
    (h : ∀ v ∈ q.bands s o, v.check q.seg w) :
    o.Valid (F.states z) := by
  let r := Rope.site s q.proof.i q.proof.a o
  let g := F.site (F.walk o.path) o.k false
  let a := Plane.seed ρ q.proof.i q.proof.a
  have he : r.val ρ t x = g a := Rope.site_ok f _ _ _
  have ht (k) := Rope.test_ok f.h f.box q.seg r (Rope.site_valid _ _ _ ha _) k
  have hu (k) : r.test ρ t k x = ((ρ^(6*k+3)*g a).re-(ρ^3).re)*((H:ℝ)*16) := by
    rw [Rope.test_eq,he]
  have hpos : 0 < (H:ℝ)*16 := mul_pos Hpos (by norm_num)
  rw [F.view]
  change z.mother g ↔ o.side=0
  unfold bands at h
  split at h
  · rename_i hh
    refine iff_of_true (z.in_of g ?_) hh
    apply f.h.inside
    intro k
    have hs := Band.positive (Band.minus (ht k.val)) hw hx
      (h _ (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩))
    rw [hu] at hs
    exact sub_neg.mp (neg_of_mul_neg_left (neg_pos.mp hs) hpos.le)
  · rename_i hh
    refine iff_of_false (fun hz => ?_) hh
    have hs := Band.positive (ht (o.side-1)) hw hx (h _ (List.mem_cons_self ..))
    rw [hu] at hs
    exact (f.h.cap (z.weak g hz) (o.side-1)).not_gt
      (sub_pos.mp (pos_of_mul_pos_left hs hpos.le))

theorem exclude (ht : Complete s.n (table s.n)) {u : Segment} (hx : u.contains x)
    (hq : q.check s) (hp : (q.region s).check w u) : False := by
  rw [Region.check,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hu : q.seg=u := hp.1
  subst u
  rw [check,Witness.check,Bool.and_eq_true,decide_eq_true_eq] at hq
  obtain ⟨z⟩ := Germ.exists_germ L (Plane.seed_mem f.h q.proof.i q.proof.a hq.1)
  apply F.rules z ht hq.2
  intro o ho
  exact sound f hw hx hq.1 z o
    (fun v hv => List.all_eq_true.mp hp.2 v (List.mem_flatMap.mpr ⟨o,ho,hv⟩))

end Sheet
end Hepta.Arc

