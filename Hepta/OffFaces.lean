module
public import Hepta.OffGuard

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


def Valid (u : Segment) (t : Param4) (x : ℝ) (z : Enclosure) :=
  ∀ f, z.tracks u t f → 0 < f x

def Satisfied (u : Segment) (t : Param4) (x : ℝ) (vs : List Enclosure) :=
  ∀ z ∈ vs, Valid u t x z

namespace Script

def faces (s : ℕ) (u : Segment) (a : Script) (v : Query) : List Enclosure :=
  let r := Cord.route s a.i a.a v.path
  match v.note with
  | .polygon k side =>
    if side=0 then (List.range 7).map fun i => ((r.panel k).band u i).flip
    else [(r.panel k).band u (side-1)]
  | .center k j minus l side => [(r.guardPt k j minus (l%3)).band u side]

def allFaces (s : ℕ) (u : Segment) (a : Script) := a.queries.flatMap (a.faces s u)

def ok (a : Script) := decide (good a.a) && a.check

variable {L : Layout 7} {s : ℕ} {F : Model L} {t : Param4} {x : ℝ}
    (f : Actual s F ρ t x) {u : Segment} {a : Script}
include f

theorem agrees (ha : good a.a) (z : Germ L (Offset.seed ρ a.i a.a)) (o : Query)
    (h : Satisfied u t x (a.faces s u o)) :
    Agrees (F.states z) (F.allowedAt (x:=Offset.seed ρ a.i a.a)) o := by
  have hpos : 0 < (H:ℝ)*4096 := mul_pos Hpos (by norm_num)
  rcases o with ⟨p,v⟩
  let r := Cord.route s a.i a.a p
  have hr : r.valid := Cord.route_valid s _ _ ha p
  cases v with
  | polygon k side =>
    apply F.polygon
    let g := F.site (F.walk p) k false
    let b := Offset.seed ρ a.i a.a
    have he : (r.panel k).val ρ t x = g b := Cord.panel_ok f _ _ _ _
    have ht (j) := Cord.test_ok f.h f.box u (r.panel k) hr j
    have hu (j) : (r.panel k).test ρ t j x =
        ((ρ^(6*j+3)*g b).re-(ρ^3).re)*((H:ℝ)*4096) := by rw [Cord.test_eq,he]
    simp only [faces] at h
    split at h
    · rename_i hh
      refine iff_of_true (z.in_of g ?_) hh
      apply f.h.inside
      intro j
      have hs := h _ (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩) _
        (Enclosure.minus (ht j.val))
      rw [hu] at hs
      exact sub_neg.mp (neg_of_mul_neg_left (neg_pos.mp hs) hpos.le)
    · rename_i hh
      refine iff_of_false (fun hz => ?_) hh
      have hs := h _ (List.mem_cons_self ..) _ (ht (side-1))
      rw [hu] at hs
      exact (f.h.cap (z.weak g hz) (side-1)).not_gt
        (sub_pos.mp (pos_of_mul_pos_left hs hpos.le))
  | center k j minus l side =>
    intro hf
    have he := Cord.guard_ok f a.i a.a p k j minus (l%3) (Nat.mod_lt l (by decide)) hf
    have ht := Cord.test_ok f.h f.box u _ (Cord.guard_valid hr k j minus (l%3)) side
    have hs := h _ (List.mem_cons_self ..) _ ht
    rw [Cord.test_eq] at hs
    exact (f.h.cap he side).not_gt (sub_pos.mp (pos_of_mul_pos_left hs hpos.le))

theorem excludes (ho : a.ok) (h : Satisfied u t x (a.allFaces s u)) : False := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨z⟩ := Germ.exists_germ L (seed_ok f.h a.i a.a ho.1)
  apply Script.sound (F.world z) ho.2
  intro o he
  exact agrees f ho.1 z o (fun _ hv => h _ (List.mem_flatMap.mpr ⟨o,he,hv⟩))

end Script
end Hepta.Offset

