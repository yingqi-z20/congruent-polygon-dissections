module
public import Hepta.PackedScan

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

set_option maxHeartbeats 2000000

theorem reduced (v : Form) (e : ℤ) : row (reduce v e) = raw v - v.err - e := by
  simp only [row,reduce,raw,code]
  ring

def finalCell (u : Segment) (s : Coded) : Cell :=
  let f := -((-u.extra*256*s.w)/(50*Segment.factor))
  ⟨s.n-(1+B)*(s.m+f),s.m*10000000008+f.natAbs⟩

theorem pair_ok (u : Segment) (v : Enclosure) (p : Coded)
    (hs : Reads p v.start v.stop) (hw : p.w=cost v.cost)
    (ha : Capped v.start) (hb : Capped v.stop) :
    Coupled (finalCell u p) (chord u v) := by
  obtain ⟨he,hl,hr⟩ := hs
  constructor
  · simp only [finalCell,chord,bill,reduced,he,hw,hl,hr]
    ring
  · simp only [finalCell,chord,hw]
    exact ha.bound (bill u v.cost) hl
  · simp only [finalCell,chord,hw]
    exact hb.bound (bill u v.cost) hr

def adjust (u : Segment) (z : Atom) : Coded :=
  let p := scan u z.r (6*z.k+3) 0
  let a := p.n-(1+B)*(4096*C 3)
  ⟨if z.minus then -a else a,p.m+16384,p.w⟩

theorem adjust_ok (u : Segment) (z : Atom) :
    Reads (adjust u z) (z.enclose u).start (z.enclose u).stop ∧
    (adjust u z).w=cost (z.enclose u).cost := by
  obtain ⟨⟨he,hl,hr⟩,hp⟩ := correct u z.r (6*z.k+3) 0
  have lv : raw Offset.level = 4096*C 3 := by simp [raw,Offset.level,code]
  rw [price] at hp
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · cases h : z.minus <;> simp only [adjust,Atom.enclose,Enclosure.flip,Cord.band,
      Cord.upper,h,Bool.false_eq_true,ite_true,ite_false,raw_add,raw_flip,he,lv] <;> ring
  · cases h : z.minus <;> simp only [adjust,Atom.enclose,Enclosure.flip,Cord.band,
      Cord.upper,h,Bool.false_eq_true,ite_true,ite_false,Form.add,Form.flip,hl,Offset.level,
      Int.natCast_add,Nat.cast_ofNat]
  · cases h : z.minus <;> simp only [adjust,Atom.enclose,Enclosure.flip,Cord.band,
      Cord.upper,h,Bool.false_eq_true,ite_true,ite_false,Form.add,Form.flip,hr,Offset.level,
      Int.natCast_add,Nat.cast_ofNat]
  · cases h : z.minus <;> simp only [adjust,Atom.enclose,Enclosure.flip,Cord.band,
      h,Bool.false_eq_true,ite_true,ite_false,hp]

variable {ρ : ℂ} (h : Compass ρ)
include h

theorem pack_ok (u : Segment) {z : Atom} (hz : z.r.valid) :
    Coupled (pack u z) (chord u (z.enclose u)) := by
  have h₁ := Capped.upper h z.r hz u.l z.k
  have h₂ := Capped.upper h z.r hz u.r z.k
  have ha : Capped (z.enclose u).start ∧ Capped (z.enclose u).stop := by
    unfold Atom.enclose
    split
    · exact ⟨h₁.neg,h₂.neg⟩
    · exact ⟨h₁,h₂⟩
  obtain ⟨hv,hw⟩ := adjust_ok u z
  exact pair_ok u (z.enclose u) (adjust u z) hv hw ha.1 ha.2

theorem bounds_ok (u : Segment) {g : List Sign} (hg : ∀ a ∈ g, a.z.r.valid) :
    List.Forall₂ Coupled (g.map (boundA u)) (g.map (Sign.bound u)) := by
  induction g with
  | nil => exact .nil
  | cons a g ih =>
    rw [List.map_cons,List.map_cons]
    apply List.Forall₂.cons _ (ih fun v hv => hg v (List.mem_cons_of_mem _ hv))
    have ha := hg a (List.mem_cons_self ..)
    rw [boundA,Sign.bound]
    split <;> exact pack_ok h u ha

end Hepta.Offset.Dual.Packed
