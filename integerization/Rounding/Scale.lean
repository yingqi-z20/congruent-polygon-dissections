module

public import Rounding.Cut
public import Rounding.Distance
public import Rounding.Average
public import Rounding.ShiftStep

@[expose] public section
/-! Numerical obligations for a single batch. Only the two integer
radii in `Size` enter the local optimizer. -/
noncomputable section
namespace Rounding
open Graph

structure Size where
  w : ℕ
  r : ℕ

def core (B L : ℕ) := 2*B*L
def outer (B L : ℕ) := 4*B*L
def Size.extent (p : Size) (B L : ℕ) := core B L + p.w + B

def expansionK (d B L : ℕ) : ℝ :=
  (cutFactor B d : ℝ) * (2*(core B L : ℝ)+1)

def diameterD (d B L t : ℕ) (ε : ℝ) : ℕ :=
  distanceBound (expansionK d B L) B (2*(B:ℝ)) (ε/2) t

def windowCount (d B L w : ℕ) : ℕ := vol d (core B L+w) * B^2
def fringeCount (d B L w : ℕ) : ℕ :=
  B^2*d*(2*(w+B))*(2*(core B L+w)+1)^(d-1)

def momentBound (d B R r : ℕ) (M η v o : ℝ) : ℝ :=
  v * B * d * M * (d * (4*R) * (2*R+1)^d : ℝ) * (vol d r : ℝ) / r +
  v * B * d * η * vol d r + o * B * d * (2*B) * vol d r

def priceBound (d B R r ℓ D : ℕ) (M η v o : ℝ) : ℝ :=
  let C := (vol d r : ℝ) * d * B
  let P := (vol d r : ℝ) * (B : ℝ)^2 * (2*B) * B
  C * (v * (2*(B:ℝ))) * (2 * B * ℓ + P * D / ℓ) + P * momentBound d B R r M η v o

/-- Conditions on the cut-off width, the length used to bound prices
and the averaging radius. The margin lost per batch is at most ε. -/
structure Good (d B L R : ℕ) (p : Size) (M M' ε : ℝ)
    (H t ℓ : ℕ) (η a : ℝ) : Prop where
  mass : 0 ≤ M
  margin : 0 < ε
  slope : 1 ≤ H
  slow : M ≤ ε * H
  width : B^2 + (R+1)*(H*t+4) ≤ p.w
  large : p.extent B L + 2*p.r + B + B^2 ≤ outer B L
  radius : B ≤ p.r
  reach : R ≤ p.r
  count : vol d (core B L) * B < 2^t
  error : (windowCount d B L p.w : ℝ) * (M / (2:ℝ)^t) ≤ η
  tiny : η < 1
  close : η ≤ ε/2
  positive : 0 ≤ η
  allowance : 0 ≤ a
  seg : 0 < ℓ
  back : diameterD d B L t ε ≤ ℓ
  energy : priceBound d B R p.r ℓ (diameterD d B L t ε) M η
    (windowCount d B L p.w) (fringeCount d B L p.w) ≤ a^2 * (vol d p.r : ℝ)^3
  fringe : (fringeCount d B L p.w : ℝ) * (2*B) * B ≤ a * (vol d p.r : ℝ)
  small : avgConst B d (2*B) * (2*a + 1/(p.r : ℝ)) ≤ ε
  next : M + shiftConst B d (2*B) * ((p.r : ℝ)+1) ≤ M'

def FeasibleSize (d B L R : ℕ) (p : Size) (M M' ε : ℝ) : Prop :=
  ∃ H t ℓ η a, Good d B L R p M M' ε H t ℓ η a

end Rounding
