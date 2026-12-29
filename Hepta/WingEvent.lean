module
public import Hepta.WingSystems

@[expose] public section
namespace Hepta.Pack.Wing
open Complex Q42 Jet Diagram
open scoped ComplexConjugate

namespace Checked
variable {s : Plan} {L : Layout 7} {z : ℂ} {h : Pose L z s.row} (a : Checked s h)
include a

theorem minors : Valid z (shifts L) s.minors ↔
    (h.diag.relay s.b.l).det=0 ∧ (h.diag.relay s.b.r).det=0 := by
  simp only [Plan.minors,Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    a.minor a.sectors.left,a.minor a.sectors.right]

theorem middle : Valid z (shifts L) s.middle ↔
    (h.diag.relay s.b.c).vanishes ∧ (h.diag.relay s.b.l).det=0 ∧ (h.diag.relay s.b.r).det=0 := by
  rw [Plan.middle,valid_append,a.full a.sectors.center,a.minors]

theorem across : Valid z (shifts L) s.across ↔ (h.diag.joint s.b.t).across := by
  simp only [Plan.across,Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    up h,a.c,a.d,Coupled.across]

theorem back : Valid z (shifts L) s.back ↔ (h.diag.joint s.b.t).back := by
  simp only [Plan.back,Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    down h,a.d,a.e,Coupled.back,and_comm]

theorem systems : ∃ i, Valid z (shifts L) (s.system i) := by
  suffices ∃ i, Valid z (shifts L) (s.extras i) by
    obtain ⟨i,hi⟩ := this
    refine ⟨i,valid_append.mpr ⟨?_,hi⟩⟩
    simpa only [Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using a.begin_pair
  cases a.sectors.consequence with
  | wideL e => exact ⟨.wideL,(a.full a.sectors.left).mpr e⟩
  | wideR e => exact ⟨.wideR,(a.full a.sectors.right).mpr e⟩
  | free e =>
    refine ⟨.free,?_⟩
    simpa only [Plan.extras,Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,up h,down h,a.c,a.d,Coupled.free] using e
  | acrossC e f => exact ⟨.acrossC,valid_append.mpr ⟨a.across.mpr e,(a.full a.sectors.center).mpr f⟩⟩
  | acrossD e f g => exact ⟨.acrossD,valid_append.mpr ⟨a.across.mpr e,a.minors.mpr ⟨f,g⟩⟩⟩
  | backC e f => exact ⟨.backC,valid_append.mpr ⟨a.back.mpr e,(a.full a.sectors.center).mpr f⟩⟩
  | backD e f g => exact ⟨.backD,valid_append.mpr ⟨a.back.mpr e,a.minors.mpr ⟨f,g⟩⟩⟩
  | dual e =>
    refine ⟨.dual,?_⟩
    simpa only [Plan.extras,Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,up h,down h,a.t,a.det,Coupled.dual] using e
  | ca e f g k =>
    refine ⟨.ca,valid_append.mpr ⟨?_,a.middle.mpr ⟨e,f,g⟩⟩⟩
    simpa [Valid,up h] using k
  | cb e f g k =>
    refine ⟨.cb,valid_append.mpr ⟨?_,a.middle.mpr ⟨e,f,g⟩⟩⟩
    simpa [Valid,down h] using k
  | cd e f g k =>
    refine ⟨.cd,valid_append.mpr ⟨?_,a.middle.mpr ⟨e,f,g⟩⟩⟩
    simpa [Valid,a.d] using k

end Checked
end Hepta.Pack.Wing

