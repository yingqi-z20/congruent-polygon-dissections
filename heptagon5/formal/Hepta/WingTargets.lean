module
public import Hepta.Vacant
public import Hepta.WingEvent

@[expose] public section
namespace Hepta.Pack.Wing
open Complex Q42 Jet Diagram
open scoped ComplexConjugate


def usableB (l : Line) := decide (NumK.evalL l.b % 43 ≠ 0)
def axisB (l : Line) : List Term :=
  [plain l.b * .var 3 - reflected l.b * .var 2,
   plain l.b * .var 0 - plain l.a * .var 2,
   plain l.b * .var 4 - plain l.c * .var 2]
def targetB (l : Line) := (axisB l).map fun f => f*f
def raiseA (s : Plan) (l : Line) := (axis l).map fun f => s.up*f

variable {L : Layout 7} {z : ℂ} {w : Run} {l k : Line} {s : Plan} {i : Branch}

theorem hitB (h : Pose L z w) (hl : usableB l) (hv : Valid z (shifts L) (targetB l)) :
    l.realizes L z := by
  have H : Valid z (shifts L) (axisB l) := by
    intro f hf
    have hh := hv (f*f) (List.mem_map_of_mem (f:=fun t => t*t) hf)
    rw [Term.ev_mul] at hh
    exact (mul_eq_zero.mp hh).elim id id
  simp only [axisB,Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.ev_sub,
    Term.ev_mul,plain_ev,reflected_ev _ h.prim,Term.ev_var] at H
  obtain ⟨h₁,h₂,h₃⟩ := H
  have hb : zval z l.b ≠ 0 := usable_ne (l:=⟨l.d,l.b,l.a,l.c⟩) h.prim hl
  obtain ⟨u,hu⟩ := real_scale (t:=L.f 3 0) hb h₁
  have he (x b : ℂ) (hh : zval z l.b*x-b*L.f 3 0=0) : x=u*b := by
    apply mul_left_cancel₀ hb
    rw [hu] at hh
    linear_combination hh
  refine ⟨u,fun i => ?_⟩
  fin_cases i
  · exact h.zero.trans (by change (0:ℂ) = u*zval z []; simp [zval])
  · exact h.one.trans (by change (0:ℂ) = u*zval z []; simp [zval])
  · exact he _ _ h₂
  · exact hu
  · exact he _ _ h₃

def Finish (s : Plan) (i : Branch) : Prop :=
  ∀ {L : Layout 7} {z : ℂ}, Pose L z s.row → shifts L ≠ 0 →
    Valid z (shifts L) (s.system i) → False

theorem dead (c : Vacant (s.system i)) : Finish s i :=
  fun h hx hv => c.absurd h.prim hx hv

theorem single (hl : usable l) (nl : NoLine s.row l)
    (c : Certified (s.system i) (target l)) : Finish s i :=
  fun h hx hv => nl h (hit h hl (applyCert c h.prim hx hv))

theorem second (hl : usableB l) (nl : NoLine s.row l)
    (c : Certified (s.system i) (targetB l)) : Finish s i :=
  fun h hx hv => nl h (hitB h hl (applyCert c h.prim hx hv))

theorem double (hl : usable l) (hk : usable k) (nl : NoLine s.row l) (nk : NoLine s.row k)
    (c : Certified (s.system i) (splitTarget l k)) : Finish s i :=
  fun h hx hv => (hit_two h hl hk (applyCert c h.prim hx hv)).elim (nl h) (nk h)

theorem partialA (hl : usable l) (nl : NoLine s.row l) (ha : Finish s .ca)
    (c : Certified (s.system .cb) (raiseA s l)) : Finish s .cb := by
  intro L z h hx hv
  by_cases he : s.up.ev z (shifts L)=0
  · apply ha h hx
    obtain ⟨p,q⟩ := valid_append.mp hv
    exact valid_append.mpr ⟨p,valid_append.mpr ⟨by simpa [Valid] using he,(valid_append.mp q).2⟩⟩
  apply nl h
  apply on_axis h hl
  intro f hf
  have hh := applyCert c h.prim hx hv _ (List.mem_map_of_mem (f:=fun t => s.up*t) hf)
  rw [Term.ev_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left he

theorem exclude (hr : s.ready) (hp : s.shape) (nl : NoLine s.row l)
    (done : ∀ i, Finish s i) : Blocked s.row := by
  intro L z h
  by_cases hx : shifts L=0
  · exact nl h (zero_line h hx l)
  obtain ⟨i,e⟩ := (show Checked s h from ⟨hr,hp⟩).systems
  exact done i h hx e

end Hepta.Pack.Wing

