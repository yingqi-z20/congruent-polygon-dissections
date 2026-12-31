module

public import Poly.HexPlaneStrip
public import Hepta.Balance

@[expose] public section

/-! Weighted endpoint jumps along a fixed direction. -/

noncomputable section
namespace Poly.HexStrip
open Hepta

def flux (C : Set ℂ) (d : ℂ) (W : ℂ → ℝ) : ℝ := ∑ᶠ z : ℂ, tip C z d • W z

end Poly.HexStrip
