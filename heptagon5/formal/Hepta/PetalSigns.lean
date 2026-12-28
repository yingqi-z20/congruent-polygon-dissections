module
public import Hepta.PetalTrail

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

def Plane.level : Plane := ⟨16*C 3,0,0,0,16⟩

theorem Plane.level_ok {ρ : ℂ} (h : Compass ρ) (t : Param) :
    level.tracks t ((ρ^3).re*H*16) := by
  simp only [tracks,level,val]
  push_cast
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp (h.estimate 3)).1,(abs_le.mp (h.estimate 3)).2]

def Trail.above (p : Trail) (j : ℕ) := (p.read (6*j+3)).add Plane.level.flip

def Observation.signs (s : Setup) (i a : ℕ) (o : Observation) : List Plane :=
  let p := (Trail.route s i a o.path).site s o.k false
  if o.side = 0 then (List.range 7).map fun j => (p.above j).flip
  else [p.above (o.side-1)]

theorem Plane.true_sign {t : Param} {v : Plane} {a : ℝ} (h : v.tracks t a)
    (he : (v.e:ℝ) < v.val t) : 0 < a := by
  linarith only [(abs_le.mp h).1,he]

variable {L : Layout 7} {s : Setup} {F : Fan L s.n} {ρ : ℂ} {t : Param}
    (f : Instance s F ρ t)
include f

theorem Observation.sign_ok (i a : ℕ) (ha : a ≤ 16) (w : Germ L (Plane.seed ρ i a))
    (o : Observation) (h : ∀ v ∈ o.signs s i a, (v.e:ℝ) < v.val t) :
    o.Valid (F.states w) := by
  let p := (Trail.route s i a o.path).site s o.k false
  let g := F.site (F.walk o.path) o.k false
  let z := Plane.seed ρ i a
  have hp : p.valid := Trail.route_ok s i a ha _
  have he : p.val ρ t = g z :=
    Trail.site_ok f _ o.k false _ _ (Trail.route_val f i a o.path)
  have side (j : ℕ) : (p.above j).tracks t
      (((ρ^(6*j+3)*g z).re - (ρ^3).re) * ((H:ℝ)*16)) := by
    have hh := Trail.read_ok f.h f.box p hp (6*j+3)
    rw [he] at hh
    exact Plane.eq (hh.add (Plane.level_ok f.h _).flip) (by ring)
  have hpos : 0 < (H:ℝ)*16 := mul_pos Hpos (by norm_num)
  rw [F.view]
  change w.mother g ↔ o.side=0
  unfold signs at h
  split at h
  · rename_i hh
    refine iff_of_true (w.in_of g ?_) hh
    apply f.h.inside
    intro j
    have hs := Plane.true_sign (side j.val).flip
      (h _ (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩))
    exact sub_neg.mp (neg_of_mul_neg_left (neg_pos.mp hs) hpos.le)
  · rename_i hh
    refine iff_of_false (fun hw => ?_) hh
    have hs := Plane.true_sign (side (o.side-1)) (h _ (List.mem_cons_self ..))
    exact (f.h.cap (w.weak g hw) (o.side-1)).not_gt
      (sub_pos.mp (pos_of_mul_pos_left hs hpos.le))

structure Witness where
  i : ℕ
  a : ℕ
  script : Script

def Witness.check (s : Setup) (q : Witness) := decide (q.a≤16) && q.script.accept s.n
def Witness.region (s : Setup) (q : Witness) :=
  (q.script.needs .origin).flatMap (Observation.signs s q.i q.a)

theorem Witness.exclude (ht : Complete s.n (table s.n)) {q : Witness} (hq : q.check s)
    (hs : ∀ v ∈ q.region s, (v.e:ℝ) < v.val t) : False := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hq
  obtain ⟨w⟩ := Germ.exists_germ L (Plane.seed_mem f.h q.i q.a hq.1)
  apply F.rules w ht hq.2
  intro o ho
  exact Observation.sign_ok f _ _ hq.1 w o
    (fun v hv => hs _ (List.mem_flatMap.mpr ⟨o,ho,hv⟩))

end Hepta.Petal
