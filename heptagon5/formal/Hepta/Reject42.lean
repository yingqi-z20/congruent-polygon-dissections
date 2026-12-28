module
public import Hepta.AimLines

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


def Blocked (w : Run) := ∀ {L : Layout 7} {z : ℂ}, ¬ Pose L z w
def Certified (u v : List Term) : Prop := ∃ m c, proveAll m c u v

def Rates.good (r : Rates) : Bool :=
  decide (r.row ∈ runs) && (!r.row.extra) && r.ready

theorem Rates.readable {r : Rates} (hr : r.good) {L : Layout 7} {z : ℂ}
    (h : Pose L z r.row) : Readable r h := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hr
  exact ⟨hr.1.1,hr.1.2,hr.2⟩

theorem applyCert {u v : List Term} (h : Certified u v) {z : ℂ} (hz : IsPrimitiveRoot z 42)
    {x : Fin 6 → ℂ} (hx : x≠0) (hu : Valid z x u) : Valid z x v := by
  obtain ⟨m,c,hm⟩ := h
  exact proveAll_ok hz hx hm hu

theorem impose {r : Rates} {v : List Term} (hr : r.good)
    (hc : ∀ i, Certified (r.system i) v)
    {L : Layout 7} {z : ℂ} (h : Pose L z r.row) (hx : shifts L≠0) : Valid z (shifts L) v := by
  obtain ⟨i,hi⟩ := (Rates.readable hr h).system
  exact applyCert (hc i) h.prim hx hi

theorem simple {r : Rates} {l : Line} (hr : r.good) (hl : usable l) (hn : NoLine r.row l)
    (hc : ∀ i, Certified (r.system i) (target l)) : Blocked r.row := by
  intro L z h
  apply hn h
  by_cases hx : shifts L=0
  · exact zero_line h hx _
  exact hit h hl (impose hr hc h hx)

theorem two_lines {r : Rates} {l k : Line} (hr : r.good) (hl : usable l) (hk : usable k)
    (hn : NoLine r.row l) (hn' : NoLine r.row k)
    (hc : ∀ i, Certified (r.system i) (splitTarget l k)) : Blocked r.row := by
  intro L z h
  by_cases hx : shifts L=0
  · exact hn h (zero_line h hx _)
  exact (hit_two h hl hk (impose hr hc h hx)).elim (hn h) (hn' h)

def Rates.complete (r : Rates) := r.ba 33 :: r.every

theorem refine_edge {r : Rates} {l : Line} (hr : r.good)
    (ho : r.row.side) (hl : usable l) (hn : NoLine r.row l)
    (hc : ∀ i, Certified (r.system i) r.complete)
    (hk : Certified r.narrow (target l)) : Blocked r.row := by
  intro L z h
  apply hn h
  by_cases hx : shifts L=0
  · exact zero_line h hx _
  have hv := impose hr hc h hx
  have a := Rates.readable hr h
  apply hit h hl
  apply applyCert hk h.prim hx
  rw [Rates.narrow,valid_append,valid_append]
  refine ⟨⟨a.common,fun t ht => hv t (List.mem_cons_of_mem _ ht)⟩,?_⟩
  have hh := a.raw ho (hv _ (List.mem_cons_self ..))
  simpa [Valid] using hh

end Hepta.Pack

