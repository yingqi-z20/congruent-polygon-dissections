/-
  Exact orbit recurrences for the positive centre of the regular undecagon.
  No geometry or convenience hypothesis on the size of the rotation group
  is encoded by the proof tactics. See README.md for the dictionary.
-/
import Std

namespace Undecagon

/-- Angles are scaled by h, so a turn is 11h. Extend the three binary
    functions by zero outside the subgroup of available labels. -/
structure Orbit (h a b : Int) where
  P : Int → Int
  M : Int → Int
  L : Int → Int
  valP : ∀ x, 0 ≤ P x ∧ P x ≤ 1
  valM : ∀ x, 0 ≤ M x ∧ M x ≤ 1
  valL : ∀ x, 0 ≤ L x ∧ L x ≤ 1
  perP : ∀ x, P (x + 11*h) = P x
  perM : ∀ x, M (x + 11*h) = M x
  perL : ∀ x, L (x + 11*h) = L x
  left : ∀ x, P (x-a) + P (x+b) + M x = L x
  right : ∀ x, M (x+a) + M (x-b) + P x = L x
  anchor : L 0 = 1

namespace Orbit
variable {h a b : Int} (o : Orbit h a b)

def Q (x : Int) := o.P x + o.M (-x)
def Gap := ∀ x, -h < x → x < h → x ≠ 0 → o.L x = 0
def Hole := ∀ x, 11*h ≤ 8*x → 8*x ≤ 13*h → o.Q x = 0
def Ban := o.Q (-a) = 0 ∧ o.Q b = 0

theorem valQ (x) : 0 ≤ o.Q x ∧ o.Q x ≤ 2 := by
  unfold Q
  have := o.valP x
  have := o.valM (-x)
  omega

theorem perQ (x) : o.Q (x + 11*h) = o.Q x := by
  unfold Q
  rw [o.perP]
  have r := o.perM (-(x + 11*h))
  rw [show -(x + 11*h) + 11*h = -x by omega] at r
  omega

theorem mass (x) :
    o.Q (x-a) + o.Q (x+b) + o.Q (-x) = o.L x + o.L (-x) := by
  unfold Q
  have := o.left x
  have r := o.right (-x)
  rw [show -x+a = -(x-a) by omega, show -x-b = -(x+b) by omega] at r
  rw [show - -x = x by omega]
  omega

theorem even (x) :
    o.Q (x-a) + o.Q (x+b) - o.Q x =
    o.Q (-x-a) + o.Q (-x+b) - o.Q (-x) := by
  have := o.mass x
  have r := o.mass (-x)
  rw [show - -x = x by omega] at r
  omega

theorem root (ban : o.Ban) : o.Q 0 = 2 := by
  have m := o.mass 0
  simp [o.anchor,ban.1,ban.2] at m
  omega

theorem leftZero {x} (lx : o.L x = 0) :
    o.P (x-a) = 0 ∧ o.P (x+b) = 0 ∧ o.M x = 0 := by
  have := o.left x
  have := o.valP (x-a)
  have := o.valP (x+b)
  have := o.valM x
  omega

theorem rightZero {x} (lx : o.L x = 0) :
    o.M (x+a) = 0 ∧ o.M (x-b) = 0 ∧ o.P x = 0 := by
  have := o.right x
  have := o.valM (x+a)
  have := o.valM (x-b)
  have := o.valP x
  omega

theorem gapTriple (gap : o.Gap) {x} (l : -h < x) (r : x < h) (n : x ≠ 0) :
    o.Q (x-a) = 0 ∧ o.Q (x+b) = 0 ∧ o.Q (-x) = 0 := by
  have := o.mass x
  have := gap x l r n
  have := gap (-x) (by omega) (by omega) (by omega)
  have := o.valQ (x-a)
  have := o.valQ (x+b)
  have := o.valQ (-x)
  omega

theorem gapQ (gap : o.Gap) {x} (l : -h < x) (r : x < h) (n : x ≠ 0) :
    o.Q x = 0 := by
  have u := (o.gapTriple gap (x := -x) (by omega) (by omega) (by omega)).2.2
  rwa [show - -x = x by omega] at u

theorem fromZero (gap : o.Gap) (ban : o.Ban) {x} (l : -h < x) (r : x < h) :
    o.Q (x-a) = 0 ∧ o.Q (x+b) = 0 := by
  by_cases hx : x = 0
  · subst x
    simpa [Ban] using ban
  · have := o.gapTriple gap l r hx
    exact ⟨this.1, this.2.1⟩

/-- Local coordinates about T = 11h - a - b. -/
theorem eq7 (gap : o.Gap) (ban : o.Ban) (s : Int)
    (l : 10*h < s+a+b) (r : s+a+b < 12*h) :
    o.Q s + o.Q (b-s) = o.Q (-s) + o.Q (s-a) := by
  have i := (o.fromZero gap ban (x := s+a+b-11*h) (by omega) (by omega)).1
  have j := (o.fromZero gap ban (x := 11*h-s-a-b) (by omega) (by omega)).2
  have ii := o.perQ (s+a+b-11*h-a)
  rw [show s+a+b-11*h-a+11*h = s+b by omega] at ii
  rw [show 11*h-s-a-b+b = -s-a + 11*h by omega, o.perQ] at j
  have u := o.even s
  rw [show -s+b = b-s by omega] at u
  omega


private theorem impulse (gap : o.Gap) (ban : o.Ban) {x} (l : -h < x) (r : x < h) :
    o.Q x = if x = 0 then 2 else 0 := by
  split
  next h0 => rw [h0, o.root ban]
  next h0 => exact o.gapQ gap l r h0

theorem eq8 (gap : o.Gap) (ban : o.Ban) (s : Int)
    (l : 10*h < s+a+b) (r : s+a+b < 12*h)
    (l' : 10*h < s+2*b) (r' : s+2*b < 12*h) :
    o.Q (-s) = o.Q (s+(b-a)) + (if s = 11*h-2*b then 2 else 0)
      - (if s = 11*h-a-b then 2 else 0) := by
  have i := (o.fromZero gap ban (x := s+a+b-11*h) (by omega) (by omega)).1
  have j := (o.fromZero gap ban (x := 11*h-s-2*b) (by omega) (by omega)).2
  have ii := o.perQ (s+a+b-11*h-a)
  rw [show s+a+b-11*h-a+11*h = s+b by omega] at ii
  rw [show 11*h-s-2*b+b = -(s+b) + 11*h by omega, o.perQ] at j
  have m := o.impulse gap ban (x := s+b+b-11*h) (by omega) (by omega)
  have n := o.impulse gap ban (x := -(s+b)-a+11*h) (by omega) (by omega)
  rw [o.perQ] at n
  have k := o.perQ (s+b+b-11*h)
  rw [show s+b+b-11*h+11*h = s+b+b by omega] at k
  have u := o.even (s+b)
  rw [show s+b-a = s+(b-a) by omega, show -(s+b)+b = -s by omega] at u
  simp only [show s+b+b-11*h = 0 ↔ s = 11*h-2*b by omega] at m
  simp only [show -(s+b)-a+11*h = 0 ↔ s = 11*h-a-b by omega] at n
  omega

/-- The impulse at the first forward step. -/
theorem first (gap : o.Gap) (ban : o.Ban)
    (pos : a < b) (small : b-a < h) : o.Q (11*h-2*a) = 2 := by
  have n := o.eq8 gap ban (11*h-a-b) (by omega) (by omega) (by omega) (by omega)
  rw [show 11*h-a-b+(b-a) = 11*h-2*a by omega, ite_eq_right (show 11*h-a-b ≠ 11*h-2*b by omega),
      ite_eq_left rfl] at n
  have := o.valQ (11*h-2*a)
  have := o.valQ (-(11*h-a-b))
  omega


/-- Finite descent without a numerical bound on the number of steps. -/
private theorem slide (step stop : Int) (pos : 0 < step)
    (inv : Int → Prop)
    (next : ∀ r, inv r → stop < r → inv (r-step))
    (s : Int) (start : inv s) : ∃ r, inv r ∧ r ≤ stop := by
  by_cases e : s ≤ stop
  · exact ⟨s,start,e⟩
  · exact slide step stop pos inv next (s-step) (next s start (by omega))
termination_by (s-stop).toNat
decreasing_by omega

private theorem rise (step stop : Int) (pos : 0 < step)
    (inv : Int → Prop)
    (next : ∀ r, inv r → r < stop → inv (r+step))
    (s : Int) (start : inv s) : ∃ r, inv r ∧ stop ≤ r := by
  by_cases e : stop ≤ s
  · exact ⟨s,start,e⟩
  · exact rise step stop pos inv next (s+step) (next s start (by omega))
termination_by (stop-s).toNat
decreasing_by omega

theorem bandOne (gap : o.Gap) (ban : o.Ban) (hole : o.Hole)
    (hm : h % 6 = 0) (am : a % 6 = 1 ∨ a % 6 = 5) (bm : b % 6 = a % 6)
    (ha : 35*h ≤ 8*a) (hab : a < b) (hb : 32*b ≤ 145*h)
    (close : 32*(b-a) ≤ h) : False := by
  let T := 11*h-a-b
  let inv := fun s => 51*h < 32*s ∧ s ≤ T ∧ s % 6 = T % 6 ∧ (s = T ∨ 2 ≤ o.Q s)
  have step : ∀ r, inv r → 13*h/8 < r → inv (r-(b-a)) := by
    intro r hr high
    obtain ⟨_,lim,rem,mark⟩ := hr
    let s := r-(b-a)
    have hl : 51*h < 32*s := by omega
    have ht : s < 11*h-a-b := by unfold T at lim; omega
    have sm : s % 6 = T % 6 := by omega
    have exc : a-s ≠ 11*h-a-b := by unfold T at sm; omega
    have u := o.eq7 gap ban s (by omega) (by omega)
    have v := o.eq8 gap ban s (by omega) (by omega) (by omega) (by omega)
    have w := o.eq8 gap ban (a-s) (by omega) (by omega) (by omega) (by omega)
    rw [show -(a-s) = s-a by omega, show a-s+(b-a) = b-s by omega,
        ite_eq_right exc] at w
    rw [show s+(b-a) = r by omega, ite_eq_right (show s ≠ 11*h-a-b by omega)] at v
    refine ⟨hl, by unfold T; omega, sm, Or.inr ?_⟩
    change 2 ≤ o.Q s
    have := o.valQ r
    unfold T at mark
    split at v <;> split at w <;> omega
  obtain ⟨x,⟨lo,_,_,mark⟩,hi⟩ :=
    slide (b-a) (13*h/8) (by omega) inv step T ⟨by unfold T; omega, by omega, rfl, Or.inl rfl⟩
  have := hole x (by omega) (by omega)
  unfold T at mark
  omega


/-- The two alternative intervals in the hypothesis are common to the forbidden
    arcs of radius two as t ranges in [19/4,45/8] and [45/8,25/4]. -/
theorem bandTwo (gap : o.Gap) (ban : o.Ban) (hole : o.Hole)
    (ha : 39*h ≤ 8*a) (hab : a < b) (hb : b < 5*h)
    (projection :
        (∀ x, 29*h ≤ 8*x → 8*x ≤ 33*h → o.Q x = 0) ∨
        (∀ x, 7*h ≤ x → 8*x ≤ 61*h → o.Q x = 0)) : False := by
  rcases projection with down | up
  · let T := 11*h-a-b
    let inv := fun s => 7*h ≤ 8*s ∧ s ≤ T ∧ (s = T ∨ 2 ≤ o.Q s)
    have step : ∀ r, inv r → h-1 < r → inv (r-(b-a)) := by
      intro r hr high
      obtain ⟨_,lim,mark⟩ := hr
      let s := r-(b-a)
      have hl : 7*h ≤ 8*s := by omega
      have ht : s < 11*h-a-b := by unfold T at lim; omega
      have u := o.eq7 gap ban s (by omega) (by omega)
      have v := o.eq8 gap ban s (by omega) (by omega) (by omega) (by omega)
      rw [show s+(b-a) = r by omega, ite_eq_right (show s ≠ 11*h-a-b by omega)] at v
      have := o.valQ r
      have := o.valQ (s-a)
      have := down (b-s) (by omega) (by omega)
      refine ⟨hl, by unfold T; omega, Or.inr ?_⟩
      change 2 ≤ o.Q s
      unfold T at mark
      split at v <;> omega
    obtain ⟨x,⟨lo,_,mark⟩,hi⟩ :=
      slide (b-a) (h-1) (by omega) inv step T ⟨by unfold T; omega, by omega, Or.inl rfl⟩
    have := o.gapQ gap (x := x) (by omega) (by omega) (by omega)
    unfold T at mark
    omega
  · let A := 11*h-2*a
    let inv := fun s => A ≤ s ∧ 8*s < 13*h ∧ 2 ≤ o.Q s
    have step : ∀ s, inv s → s < (3*h+1)/2 → inv (s+(b-a)) := by
      intro s hs low
      obtain ⟨lim,_,val⟩ := hs
      unfold A at lim
      have u := o.eq7 gap ban s (by omega) (by omega)
      have v := o.eq8 gap ban s (by omega) (by omega) (by omega) (by omega)
      rw [ite_eq_right (show s ≠ 11*h-a-b by omega),
          ite_eq_right (show s ≠ 11*h-2*b by omega)] at v
      have t := up (s-a+11*h) (by omega) (by omega)
      rw [o.perQ] at t
      have := o.valQ (b-s)
      refine ⟨by unfold A; omega, by omega, ?_⟩
      omega
    have start : inv A := by
      have v : o.Q A = 2 := o.first gap ban hab (by omega)
      exact ⟨by omega,by unfold A; omega,by omega⟩
    obtain ⟨x,⟨_,hi,mark⟩,lo⟩ :=
      rise (b-a) ((3*h+1)/2) (by omega) inv step A start
    have := hole x (by omega) (by omega)
    omega


theorem atB (gap : o.Gap) (ha : 0 < a) (small : a < h) : o.L b = 1 := by
  have z := o.rightZero (gap (-a) (by omega) (by omega) (by omega))
  rw [show -a+a = 0 by omega] at z
  have u := o.left 0
  simp only [Int.zero_sub, Int.zero_add, o.anchor] at u
  have := o.right b
  have := o.valM (b+a)
  have := o.valM (b-b)
  have := o.valL b
  omega

theorem advance (gap : o.Gap) {r} (l : 0 < r+a) (hi : r+a < h)
    (occ : o.L (b-r) = 1) :
    o.L (2*b-r) = 1 ∧ (o.Q (2*b-r) = 0 → o.L (b-(r+a)) = 1) := by
  have z := (o.leftZero (gap (-(r+a)) (by omega) (by omega) (by omega))).2.1
  rw [show -(r+a)+b = b-r-a by omega] at z
  have u := o.left (b-r)
  rw [show b-r+b = 2*b-r by omega] at u
  have v := o.right (2*b-r)
  rw [show 2*b-r-b = b-r by omega] at v
  have := o.valM (2*b-r+a)
  have := o.valL (2*b-r)
  constructor
  · omega
  intro mark
  unfold Q at mark
  have := o.valM (-(2*b-r))
  have w := o.right (b-(r+a))
  rw [show b-(r+a)+a = b-r by omega] at w
  have := o.valM (b-(r+a)-b)
  have := o.valP (b-(r+a))
  have := o.valL (b-(r+a))
  omega

theorem nearSix (gap : o.Gap) (ha : 0 < a) (hb : 6*h ≤ b)
    (small : 2*b-12*h+2*a < h)
    (proj : ∀ s, h ≤ s → s ≤ 2*b-11*h → o.Q s = 0) : False := by
  let k := 2*b-12*h
  let inv := fun r => 0 ≤ r ∧ r ≤ k+a ∧ o.L (b-r) = 1
  have step : ∀ r, inv r → r < k+1 → inv (r+a) := by
    intro r hr low
    obtain ⟨l,_,occ⟩ := hr
    have mark := proj (2*b-r-11*h) (by unfold k at low; omega) (by omega)
    have eq := o.perQ (2*b-r-11*h)
    rw [show 2*b-r-11*h+11*h = 2*b-r by omega] at eq
    refine ⟨by omega, by omega, ?_⟩
    exact (o.advance gap (by omega) (by unfold k at low; omega) occ).2 (eq.trans mark)
  have init : inv 0 :=
    ⟨by omega,by unfold k; omega,by simpa using o.atB gap ha (by omega)⟩
  obtain ⟨r,⟨l,hi,occ⟩,endpt⟩ := rise a (k+1) ha inv step 0 init
  unfold k at hi endpt
  have occ' := (o.advance gap (by omega) (by omega) occ).1
  have p := o.perL (2*b-r-11*h)
  rw [show 2*b-r-11*h+11*h = 2*b-r by omega] at p
  have := gap (2*b-r-11*h) (by omega) (by omega) (by omega)
  omega

/-- A second use of the same step, with the target on the negative side. -/
theorem nearFive (gap : o.Gap) (ha : 0 < a) (small : 4*a ≤ h)
    (hb : 77*h ≤ 16*b) (ub : b ≤ 5*h)
    (hole : ∀ x, 11*h ≤ 8*x → 8*x ≤ 13*h → o.L (-x) = 0)
    (proj : ∀ x, h ≤ x → 8*x ≤ 11*h → o.Q (-x) = 0) : False := by
  let B := 11*h-2*b
  let k := (11*h+7)/8-B
  let inv := fun r => 0 ≤ r ∧ 8*(B+r) ≤ 13*h ∧ o.L (b-r) = 1
  have step : ∀ r, inv r → r < k → inv (r+a) := by
    intro r hr low
    obtain ⟨l,_,occ⟩ := hr
    unfold k at low
    have br : B = 11*h-2*b := rfl
    have mark := proj (B+r) (by omega) (by omega)
    have eq := o.perQ (-(B+r))
    rw [show -(B+r)+11*h = 2*b-r by omega] at eq
    refine ⟨by omega, by omega, ?_⟩
    exact (o.advance gap (by omega) (by omega) occ).2 (eq.trans mark)
  have init : inv 0 :=
    ⟨by omega, by unfold B; omega, by simpa using o.atB gap ha (by omega)⟩
  obtain ⟨r,⟨l,hi,occ⟩,endpt⟩ := rise a k ha inv step 0 init
  unfold k at endpt
  have br : B = 11*h-2*b := rfl
  have occ' := (o.advance gap (by omega) (by omega) occ).1
  have p := o.perL (-(B+r))
  rw [show -(B+r)+11*h = 2*b-r by omega] at p
  have := hole (B+r) (by omega) hi
  omega

/-- Four-vertex group at p[-1]. The geometry is used only in the gap. -/
theorem tiny (gap : ∀ x, 0 < x → x < 3*h → o.L x = 0)
    (lo : 11*h < 2*b) (hi : b < 7*h) : o.L (-a) = 1 := by
  have u := o.left 0
  simp only [Int.zero_sub, Int.zero_add, o.anchor] at u
  have zero := gap (2*b-11*h) (by omega) (by omega)
  have eq := o.perL (2*b-11*h)
  rw [show 2*b-11*h+11*h = 2*b by omega] at eq
  have w := o.rightZero (eq.trans zero)
  rw [show 2*b-b = b by omega] at w
  have v := o.left b
  rw [show b+b = 2*b by omega] at v
  have t := o.right b
  have := o.valM (b+a)
  have := o.valM (b-b)
  have s := o.right (-a)
  rw [show -a+a = 0 by omega] at s
  have := o.valM (-a-b)
  have := o.valL (-a)
  have r := o.left (-a)
  rw [show -a+b = b-a by omega] at r
  have := o.valP (-a-a)
  have := o.valM (-a)
  omega

end Orbit
end Undecagon


#print axioms Undecagon.Orbit.even
#print axioms Undecagon.Orbit.eq7
#print axioms Undecagon.Orbit.eq8
#print axioms Undecagon.Orbit.first
#print axioms Undecagon.Orbit.bandOne
#print axioms Undecagon.Orbit.bandTwo
#print axioms Undecagon.Orbit.nearSix
#print axioms Undecagon.Orbit.nearFive
#print axioms Undecagon.Orbit.tiny
