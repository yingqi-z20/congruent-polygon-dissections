module

public import Poly.SectorFitsCoordinates

@[expose] public section

/-! Interpreting the integer probes as actual sample points and
recovering all coordinates used in the finite constraints. -/

noncomputable section
namespace Poly.Lift.Restrict.Window

variable {K : Kind} {u w : ℝ} {c g : Bool} {p : ℕ × ℕ} {h : ℕ}

def base (K : Kind) (w u : ℝ) (c : Bool) (p : ℕ × ℕ) : Point :=
  (if c then 1 - coord K w u p.1 else coord K w u p.1,coord K w u p.2)

def atProbe (K : Kind) (w u : ℝ) (c : Bool) (p : ℕ × ℕ) (f : Bool) :=
  sample (base K w u c p) f

theorem in_target (hs : Scale K w u) (hh : 2*w ≤ 1) (hp : p ∈ probes K.w c) (f : Bool) :
    target c f (atProbe K w u c p f) := by
  have hu := hs.origin
  have hu' := hs.pos
  cases c
  · simp [probes] at hp
    rcases hp with rfl|rfl|rfl <;> cases f <;>
      simp [target,atProbe,base,sample] <;> constructor <;> linarith
  · have hi := (near_probe hp).1.le
    have hij : p.2 ≤ p.1 := by
      have he := w_pos K
      simp [probes] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [he]
    have hi' : coord K w u p.1 ≤ w := (hs.strict.monotone hi).trans_eq hs.top
    have he := hs.strict.monotone hij
    have hj : 0 ≤ coord K w u p.2 := by
      simpa only [coord_zero] using hs.strict.monotone (Nat.zero_le p.2)
    cases f <;> simp only [target,atProbe,base,sample,Bool.false_eq_true,ite_false,
      ite_true,Prod.fst_swap,Prod.snd_swap] <;> exact ⟨by linarith,hj,by linarith⟩

def indices (c g : Bool) (p : ℕ × ℕ) (h : ℕ) :=
  (if g then p.1 else if c then p.1+h else p.1-h, if g then p.2-h else p.2)

def allowed (c g : Bool) (p : ℕ × ℕ) (h : ℕ) : Prop :=
  if g then h ≤ p.2 else c = true ∨ h ≤ p.1

def shifted (K : Kind) (w u : ℝ) (c g : Bool) (p : ℕ × ℕ) (h : ℕ) : Point :=
  ((atProbe K w u c p g).1 - coord K w u h,(atProbe K w u c p g).2)

theorem pull_eq (K : Kind) (w u : ℝ) (c f q : Bool) (p : ℕ × ℕ) (h : ℕ) :
    pull (atProbe K w u c p f) q (coord K w u h) = shifted K w u c (f ^^ q) p h := by
  cases f <;> cases q <;> rfl

theorem translated (hs : Scale K w u) (hp : p ∈ probes K.w c)
    (hn : Near K.w h) (ha : allowed c g p h) :
    shifted K w u c g p h = atProbe K w u c (indices c g p h) g := by
  obtain ⟨hi,hj⟩ := near_probe hp
  cases g
  · cases c
    · have hle : h ≤ p.1 := by simpa [allowed] using ha
      simp [shifted,atProbe,base,sample,indices,coord_sub hs hi hn hle]
    · simp [shifted,atProbe,base,sample,indices,coord_add hs hi hn,sub_add_eq_sub_sub]
  · have hle : h ≤ p.2 := ha
    simp [shifted,atProbe,base,sample,indices,coord_sub hs hj hn hle]

theorem nonnegative_allowed (hs : Scale K w u) (hx : 0 ≤ (shifted K w u c g p h).1) :
    allowed c g p h := by
  cases g
  · cases c
    · exact Or.inr (hs.strict.le_iff_le.mp (sub_nonneg.mp hx))
    · exact Or.inl rfl
  · exact hs.strict.le_iff_le.mp (sub_nonneg.mp hx)

theorem corner_bound (hs : Scale K w u) (hp : p ∈ probes K.w c)
    (hn : Near K.w h) (ha : allowed c g p h)
    (hb : (shifted K w u c g p h).1 + (shifted K w u c g p h).2 ≤ 1-w)
    (hc : c = true) :
    (indices c g p h).2 + K.w ≤ (indices c g p h).1 := by
  rw [translated hs hp hn ha] at hb
  apply hs.strict.le_iff_le.mp
  rw [coord_add_width hs]
  subst c
  cases g <;> simp only [atProbe,sample,base,Bool.false_eq_true,ite_false,ite_true,
    Prod.fst_swap,Prod.snd_swap] at hb <;> linarith

end Poly.Lift.Restrict.Window
