module

public import Poly.SectorFitsPosition

@[expose] public section

/-! The integer source of a probe carries its exact real reading. Both
discard conditions come from the support bound of the prototype. -/

noncomputable section
namespace Poly.Lift.Restrict.Window

variable {S : Table} {d : ℕ} {G : Reading} {K : Kind} {u w : ℝ}
    {c g : Bool} {p : ℕ × ℕ} {h : ℕ}

def assign (G : Reading) (K : Kind) (w u : ℝ) (c : Bool) (v : Var) : Bool :=
  G v.2.2.1 v.2.2.2.1 v.2.2.2.2 (atProbe K w u c (v.1,v.2.1) v.2.2.1) == 1

def readOption (x : Var → Bool) : Option Var → ℕ
  | none => 0
  | some v => if x v then 1 else 0

def twist (b : Bool) (a : RealActor) := (b ^^ a.1,a.2)

def amount (n : ℕ) (side : Bool) (a : Actor) :=
  if side ^^ a.1 then n-a.2.1 else a.2.1

theorem amount_near {a : Actor} (ha : Near K.w a.2.1) (side : Bool) :
    Near K.w (amount K.w side a) := by
  unfold amount
  split
  · exact ha.compl
  · exact ha

theorem shift_eq (hs : Scale K w u) {a : Actor} (ha : Near K.w a.2.1) (side : Bool) :
    shift w (twist side (inflate K w u a)) = coord K w u (amount K.w side a) := by
  by_cases h : (side ^^ a.1) = true
  · simp [shift,twist,inflate,amount,h,coord_compl hs ha.le]
  · simp [shift,twist,inflate,amount,h]

private theorem agrees (hr : Readings S d c G) (hs : Scale K S.w u)
    (hp : p ∈ probes K.w c) (hn : Near K.w h) (ν μ : Bool) :
    G g ν μ (shifted K S.w u c g p h) =
    readOption (assign G K S.w u c)
      (if (if g then h ≤ p.2 else c = true ∨ h ≤ p.1) ∧
        (c = true → (indices c g p h).2 + K.w ≤ (indices c g p h).1)
        then some ((indices c g p h).1,(indices c g p h).2,g,ν,μ)
        else none) := by
  by_cases he : (if g then h ≤ p.2 else c = true ∨ h ≤ p.1) ∧
      (c = true → (indices c g p h).2 + K.w ≤ (indices c g p h).1)
  · rw [ite_eq_left he]
    have ht := translated hs hp hn (g := g) he.1
    rw [readOption,assign,ht]
    dsimp only
    have hl := hr.small g ν μ (atProbe K S.w u c (indices c g p h) g)
    split
    · rename_i e
      exact beq_iff_eq.mp e
    · rename_i e
      rw [beq_iff_eq] at e
      exact Nat.eq_zero_of_not_pos (fun hm => e (le_antisymm hl hm))
  · rw [ite_eq_right he,readOption]
    by_contra hm
    obtain ⟨hx,_,hb⟩ := hr.valid _ _ _ _ hm
    have ha := nonnegative_allowed hs hx
    exact he ⟨ha,corner_bound hs hp hn ha hb⟩

theorem source_eq (hr : Readings S d c G) (hs : Scale K S.w u)
    (hp : p ∈ probes K.w c) (side f q : Bool) {U : State} {a : Actor}
    (hU : U ∈ states K) (ha : a ∈ U) :
    term G S.w f (atProbe K S.w u c p f) q (twist side (inflate K S.w u a)) =
    readOption (assign G K S.w u c) (source K.w c p side f q a) := by
  have he := near_actor hU ha
  rw [term,shift_eq hs he,pull_eq]
  exact agrees hr hs hp (amount_near he side) (side ^^ a.1) (a.2.2 ^^ q)

end Poly.Lift.Restrict.Window
