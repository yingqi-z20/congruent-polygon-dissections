module
public import Hepta.OffAtom

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Dual

/-- The orientation is retained so that a strict conclusion can be reused
even at a parameter where the corresponding closed relaxation has equality. -/
structure Sign where
  z : Atom
  pos : Bool

def Sign.holds (ρ : ℂ) (t : Param4) (x : ℝ) (h : Sign) :=
  h.z.r.valid ∧ if h.pos then 0 < h.z.val ρ t x else h.z.val ρ t x ≤ 0

def Sign.bound (u : Segment) (h : Sign) :=
  chord u ((if h.pos then h.z.flip else h.z).enclose u)

def Lies (ρ : ℂ) (t : Param4) (x : ℝ) (g : List Sign) :=
  ∀ y ∈ g, y.holds ρ t x

theorem Lies.cons {t : Param4} {x : ℝ} {g : List Sign} (h : Lies ρ t x g)
    {y : Sign} (hy : y.holds ρ t x) : Lies ρ t x (y::g) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|hb
  · exact hy
  exact h _ hb

inductive Shot where
  | keep (i : ℕ)
  | ray (w : Ray)

def Shot.check (u : Segment) (g : List Sign) (z : Atom) : Shot → Bool
  | .keep i =>
    match g[i]? with
    | none => false
    | some h => h.pos && decide (h.z=z)
  | .ray w => (sum (chord u (z.enclose u) :: g.map (Sign.bound u)) w).pass

def hits (u : Segment) (g : List Sign) : List Atom → List Shot → Bool
  | [],_ => true
  | z::zs,w::ws => w.check u g z && hits u g zs ws
  | _::_,[] => false

structure Clause (s : ℕ) where
  zs : List Atom
  legal : ∀ z ∈ zs, z.r.valid
  impossible : ∀ {L : Layout 7} {F : Model L} {ρ : ℂ} {t : Param4} {x : ℝ},
    Actual s F ρ t x → (∀ z ∈ zs, 0 < z.val ρ t x) → False

def clause (s : ℕ) (a : Script) (ho : a.ok) : Clause s where
  zs := atoms s a
  legal := fun _ h => valid (of_decide_eq_true (Bool.and_eq_true_iff.mp ho).1) h
  impossible := fun f h => excludes f ho h

variable {s : ℕ} {F : Model L} {t : Param4} {x : ℝ}
    (f : Actual s F ρ t x) {u : Segment} {g : List Sign}
    (hx : u.contains x) (hg : Lies ρ t x g)

include f in
theorem Sign.sound {h : Sign} (hh : h.holds ρ t x) {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (he : x=(1-p)*eval u.l+p*eval u.r) : (h.bound u).val t p ≤ 0 := by
  have hn := F.narrow f
  obtain ⟨hv,ho⟩ := hh
  unfold Sign.bound
  split
  · rename_i ht
    rw [ite_eq_left ht] at ho
    have ha := chord_ok hn (Atom.tracks f (z:=h.z.flip) hv u) hp hp'
    rw [←he,Atom.flip_val] at ha
    exact ha.trans (neg_nonpos.mpr ho.le)
  · rename_i ht
    rw [ite_eq_right ht] at ho
    have ha := chord_ok hn (Atom.tracks f (z:=h.z) hv u) hp hp'
    rw [←he] at ha
    exact ha.trans ho

include f hx hg in
theorem impossible {w : Ray} (hh : (sum (g.map (Sign.bound u)) w).pass) : False := by
  obtain ⟨p,hp,hp',he⟩ := Segment.param hx
  apply reject (F.narrow f) hp hp' _ hh
  intro v hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  exact Sign.sound f (hg y hy) hp hp' he

include f hx hg in
theorem Shot.sound {z : Atom} (hv : z.r.valid) {w : Shot} (hh : w.check u g z) :
    0 < z.val ρ t x := by
  cases w with
  | keep i =>
    rw [check] at hh
    split at hh
    · contradiction
    · rename_i a ha
      rw [Bool.and_eq_true,decide_eq_true_eq] at hh
      have ht := (hg a (List.mem_of_getElem? ha)).2
      rwa [ite_eq_left hh.1,hh.2] at ht
  | ray w =>
    by_contra! he
    exact impossible f hx (hg.cons (y:=⟨z,false⟩) ⟨hv,he⟩) hh

include f hx hg in
theorem finish (c : Clause s) {ws : List Shot} (hh : hits u g c.zs ws) : False := by
  apply c.impossible f
  have h := c.legal
  generalize c.zs=zs at hh h ⊢
  induction zs generalizing ws with
  | nil => simp
  | cons z zs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [hits,Bool.and_eq_true] at hh
      intro a ha
      rcases List.mem_cons.mp ha with rfl|hb
      · exact Shot.sound f hx hg (h _ (List.mem_cons_self ..)) hh.1
      exact ih hh.2 (fun v hv => h v (List.mem_cons_of_mem _ hv)) _ hb

end Dual
end Hepta.Offset

