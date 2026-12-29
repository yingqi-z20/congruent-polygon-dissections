module
public import Hepta.OffFaces

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


variable {u : Segment} {t : Param4} {x : ℝ} {w : Crate}

theorem Valid.checked (hw : w.has t) (hx : u.contains x) {z : Enclosure} (hz : z.check u w) :
    Valid u t x z := fun _ hf => Enclosure.positive hf hw hx hz

theorem Valid.pair (hw : w.has t) (hx : u.contains x) {z v : Enclosure}
    (hz : z.pair u w v) : Valid u t x z ∨ Valid u t x v := by
  by_cases h : Valid u t x z
  · exact .inl h
  unfold Valid at h
  push Not at h
  obtain ⟨f,hf,h₀⟩ := h
  exact .inr fun _ hg => (Enclosure.split_ok hf hg hw hx hz).resolve_left h₀.not_gt

def together (u : Segment) (w : Crate) (a b : List Enclosure) :=
  let r := b.filter fun v => !(v.check u w)
  a.all fun z => z.check u w || r.all (fun v => z.pair u w v)

theorem together_ok (hw : w.has t) (hx : u.contains x) {a b : List Enclosure}
    (h : together u w a b) : Satisfied u t x a ∨ Satisfied u t x b := by
  by_cases ha : Satisfied u t x a
  · exact .inl ha
  unfold Satisfied at ha
  push Not at ha
  obtain ⟨z,hz,hn⟩ := ha
  unfold together at h
  have hh := List.all_eq_true.mp h z hz
  rw [Bool.or_eq_true] at hh
  have hh' := hh.resolve_left fun h' => hn (Valid.checked hw hx h')
  right
  intro v hv
  by_cases he : v.check u w
  · exact Valid.checked hw hx he
  have hb := List.all_eq_true.mp hh' v (List.mem_filter.mpr ⟨hv,by simp [he]⟩)
  exact (Valid.pair hw hx hb).resolve_left hn

/-- Share a verified script across all angle intervals on which it is used. -/
structure Checked where
  a : Script
  passed : a.ok

def Script.verify (a : Script) : Option Checked :=
  if h : a.ok then some ⟨a,h⟩ else none

structure Ticket (s : ℕ) where
  seg : Segment
  faces : List Enclosure
  excludes : ∀ {L : Layout 7} {F : Model L} {ρ : ℂ} {t : Param4} {x : ℝ},
    Actual s F ρ t x → ¬Satisfied seg t x faces

def Checked.apply (s : ℕ) (u : Segment) (v : Checked) : Ticket s :=
  ⟨u,v.a.allFaces s u, fun f h => Script.excludes f v.passed h⟩

namespace Ticket
variable {s : ℕ}
def solo (u : Segment) (w : Crate) (a : Ticket s) :=
  decide (a.seg=u) && a.faces.all (Enclosure.check u w)

def duo (u : Segment) (w : Crate) (a b : Ticket s) :=
  decide (a.seg=u ∧ b.seg=u) && together u w a.faces b.faces

variable {L : Layout 7} {F : Model L} (f : Actual s F ρ t x) (hw : w.has t)
    (hx : u.contains x)
include f hw hx
theorem solo_ok {a : Ticket s} (ha : a.solo u w) : False := by
  rw [solo,Bool.and_eq_true,decide_eq_true_eq] at ha
  apply a.excludes f
  rw [ha.1]
  exact fun z hz => Valid.checked hw hx (List.all_eq_true.mp ha.2 z hz)

theorem duo_ok {a b : Ticket s} (ha : a.duo u w b) : False := by
  rw [duo,Bool.and_eq_true,decide_eq_true_eq] at ha
  rcases together_ok hw hx ha.2 with h|h
  · exact a.excludes f (ha.1.1.symm ▸ h)
  · exact b.excludes f (ha.1.2.symm ▸ h)

end Ticket
end Hepta.Offset

