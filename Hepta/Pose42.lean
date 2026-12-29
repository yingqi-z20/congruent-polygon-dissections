module
public import Hepta.Turn42
public import Hepta.FirstMoment

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Function Complex

/-- A layout after the chosen partner has been placed at slots 0 and 1.
The linear parts are completely determined by one row and a primitive root. -/
structure Pose (L : Layout 7) (z : ℂ) (w : Run) : Prop where
  prim : IsPrimitiveRoot z 42
  zero : L.f 0 0 = 0
  one : L.f 1 0 = 0
  form : ∀ i t, L.f i t =
    L.f i 0 + z ^ (w.atIndex i).angle * swapConj (w.atIndex i).rev t

variable {g : Fin 5 → Placement} {b f : Bool} {n : Names g b f}
    {D : Diagram g 42} {z : ℂ} {v : Type42} {p q : Fin 5}
    {L : Layout 7} {w : Run}

theorem adjust_pose (he : ∀ i z, (g i).atPt z = L.f i z) (s : Spelling n D z v.w)
    (hv : v ∈ candidates f) (h : OrderPhase D z v.k v.t) (ha : D.axis^42 = 1) :
    ∃ (L' : Layout 7) (r : Run), r ∈ runs ∧ Pose L' z r := by
  obtain ⟨p,q,hne,ho,hc,ht⟩ := pointed n he
  obtain ⟨l,x,hq,hx,hl⟩ := adjust_angle s h ha ho ht
  let j := job f v.w p q l.val
  let T := L.reindexTurn ((turnBy p q).trans n.e) hx
  let V := T.rebase (T.f 0)
  have hT (i y) : T.f i y = (x:ℂ)*L.f (n.e (turnBy p q i)) y := L.reindex_apply _ hx i y
  have hV (i y) : V.f i (T.f 0 y) = T.f i y := by
    change T.f i ((T.f 0).symm (T.f 0 y)) = _
    rw [IsometryEquiv.symm_apply_apply]
  have h0 : T.f 0 (L.center (n.e p)) = 0 := by
    rw [hT,(turnBy_pair hne).1,Layout.center,IsometryEquiv.apply_symm_apply,mul_zero]
  have hV0 (i) : V.f i 0 = (x:ℂ) * L.f (n.e (turnBy p q i)) (L.center (n.e p)) := by
    exact (congrArg (V.f i) h0.symm).trans ((hV i _).trans (hT _ _))
  refine ⟨V,j,checked_runs f v hv p q l hq,s.prim,?_,?_,?_⟩
  · change T.f 0 ((T.f 0).symm 0) = _
    rw [IsometryEquiv.apply_symm_apply]
  · rw [hV0,hc,(turnBy_pair hne).2,Layout.center,IsometryEquiv.apply_symm_apply,mul_zero]
  · intro i t
    obtain ⟨y,rfl⟩ := (T.f 0).surjective t
    unfold j
    rw [hV,hV0,hT,hT,(turnBy_pair hne).1,job_at s.small f hne,← hl]
    have hh := delta he (n.e p) (n.e (turnBy p q i)) x y
    rw [sign_diff n] at hh
    exact hh

/-- Every period-42 layout, even when 42 need not be the least period,
has a representative among the 26 explicit partner placements. -/
theorem canonical (hp : L.Period 42) :
    ∃ (L' : Layout 7) (z : ℂ) (r : Run), r ∈ runs ∧ Pose L' z r := by
  obtain ⟨g,hg,he⟩ := L.exact_form
  obtain ⟨b,f,n,D,z,v,hv,s,h,ha⟩ := phased hg he hp
  obtain ⟨V,r,hr,hV⟩ := adjust_pose he s hv h ha
  exact ⟨V,z,r,hr,hV⟩

namespace Pose

variable (h : Pose L z w)

def placements (h : Pose L z w) (i : Fin 5) : Placement where
  rev := (w.atIndex i).rev
  u := ⟨z ^ (w.atIndex i).angle,by
    change _ ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_pow,h.prim.norm'_eq_one (by decide),one_pow]⟩
  t := L.f i 0

theorem at_point (i t) : (h.placements i).atPt t = L.f i t := (h.form i t).symm

theorem realizes : L.realizes h.placements := by
  intro i
  simp only [Placement.image_eq,Layout.part,show (h.placements i).atPt = L.f i from funext (h.at_point i)]

theorem constraints {j : ℕ} (hj : j = 0 ∨ (7 ∣ j ∧ Odd j)) :
    WeightMoment.Valid h.placements j := by
  rcases hj with rfl|⟨hd,ho⟩
  · exact WeightMoment.area h.at_point
  · exact WeightMoment.edge h.realizes hd ho

end Pose
end Hepta.Q42

