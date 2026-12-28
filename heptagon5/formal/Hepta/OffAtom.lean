module
public import Hepta.OffQuad

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Dual

deriving instance DecidableEq for Part
deriving instance DecidableEq for Cord

structure Atom where
  r : Cord
  k : ℕ
  minus : Bool
  deriving DecidableEq

def Atom.val (z : Atom) (ρ : ℂ) (t : Param4) (x : ℝ) :=
  if z.minus then -z.r.test ρ t z.k x else z.r.test ρ t z.k x

def Atom.enclose (z : Atom) (u : Segment) : Enclosure :=
  let v := z.r.band u z.k
  if z.minus then v.flip else v

def Atom.flip (z : Atom) : Atom := ⟨z.r,z.k,!z.minus⟩

theorem Atom.flip_val (z : Atom) (t : Param4) (x : ℝ) :
    z.flip.val ρ t x = -z.val ρ t x := by
  cases e : z.minus <;> simp [flip,val,e]

theorem Atom.tracks {s : ℕ} {F : Model L} {t : Param4} {x : ℝ}
    (f : Actual s F ρ t x) {z : Atom} (hz : z.r.valid) (u : Segment) :
    (z.enclose u).tracks u t (z.val ρ t) := by
  have hg := Cord.test_ok f.h f.box u z.r hz z.k
  cases e : z.minus
  · simpa only [val,enclose,e,Bool.false_eq_true,ite_false,show z.val ρ t = _ from
      funext fun w => show z.val ρ t w = z.r.test ρ t z.k w by simp [val,e]] using hg
  · rw [show z.val ρ t = (fun w => -z.r.test ρ t z.k w) from funext fun w => by simp [val,e]]
    simpa only [enclose,e,ite_true] using Enclosure.minus hg

def observe (s : ℕ) (a : Script) (v : Query) : List Atom :=
  let r := Cord.route s a.i a.a v.path
  match v.note with
  | .polygon k side =>
    if side=0 then (List.range 7).map fun i => ⟨r.panel k,i,true⟩
    else [⟨r.panel k,side-1,false⟩]
  | .center k j minus l side => [⟨r.guardPt k j minus (l%3),side,false⟩]

def atoms (s : ℕ) (a : Script) := a.queries.flatMap (observe s a)

theorem valid {s : ℕ} {a : Script} (ha : good a.a) {z : Atom} (hz : z ∈ atoms s a) :
    z.r.valid := by
  obtain ⟨⟨p,v⟩,_,ht⟩ := List.mem_flatMap.mp hz
  have hr := Cord.route_valid s a.i a.a ha p
  cases v with
  | polygon k side =>
    simp only [observe] at ht
    split at ht
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      exact hr
    · rw [List.mem_singleton] at ht
      subst z
      exact hr
  | center k j b l side =>
    simp only [observe,List.mem_singleton] at ht
    subst z
    exact Cord.guard_valid hr _ _ _ _

variable {s : ℕ} {F : Model L} {t : Param4} {x : ℝ}
    (f : Actual s F ρ t x) {a : Script}
include f

theorem agrees (z : Germ L (Offset.seed ρ a.i a.a)) (o : Query)
    (h : ∀ v ∈ observe s a o, 0 < v.val ρ t x) :
    Agrees (F.states z) (F.allowedAt (x:=Offset.seed ρ a.i a.a)) o := by
  have hpos : 0 < (H:ℝ)*4096 := mul_pos Hpos (by norm_num)
  rcases o with ⟨p,v⟩
  let r := Cord.route s a.i a.a p
  cases v with
  | polygon k side =>
    apply F.polygon
    let g := F.site (F.walk p) k false
    let b := Offset.seed ρ a.i a.a
    have he : (r.panel k).val ρ t x = g b := Cord.panel_ok f _ _ _ _
    have hu (j) : (r.panel k).test ρ t j x =
        ((ρ^(6*j+3)*g b).re-(ρ^3).re)*((H:ℝ)*4096) := by rw [Cord.test_eq,he]
    simp only [observe] at h
    split at h
    · rename_i hh
      refine iff_of_true (z.in_of g ?_) hh
      apply f.h.inside
      intro j
      have hs := h _ (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)
      change 0 < -(r.panel k).test ρ t j.val x at hs
      rw [hu] at hs
      exact sub_neg.mp (neg_of_mul_neg_left (neg_pos.mp hs) hpos.le)
    · rename_i hh
      refine iff_of_false (fun hz => ?_) hh
      have hs := h _ (List.mem_cons_self ..)
      change 0 < (r.panel k).test ρ t (side-1) x at hs
      rw [hu] at hs
      exact (f.h.cap (z.weak g hz) (side-1)).not_gt
        (sub_pos.mp (pos_of_mul_pos_left hs hpos.le))
  | center k j minus l side =>
    intro hf
    have he := Cord.guard_ok f a.i a.a p k j minus (l%3) (Nat.mod_lt l (by decide)) hf
    have hs := h _ (List.mem_cons_self ..)
    change 0 < (r.guardPt k j minus (l%3)).test ρ t side x at hs
    rw [Cord.test_eq] at hs
    exact (f.h.cap he side).not_gt (sub_pos.mp (pos_of_mul_pos_left hs hpos.le))

theorem excludes (ho : a.ok) (h : ∀ z ∈ atoms s a, 0 < z.val ρ t x) : False := by
  rw [Script.ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨z⟩ := Germ.exists_germ L (seed_ok f.h a.i a.a ho.1)
  apply Script.sound (F.world z) ho.2
  intro o he
  exact agrees f z o (fun _ hv => h _ (List.mem_flatMap.mpr ⟨o,he,hv⟩))

end Dual
end Hepta.Offset

