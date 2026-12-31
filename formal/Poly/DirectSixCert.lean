module

public import Poly.DirectSixCertIdentity
public import Poly.DirectSixCertVerify

@[expose] public section

/-! Complete order-sixty bilinear obstruction over ℤ/181ℤ. -/
namespace Poly.DirectSix.Series
open Certificate

theorem no_pair : NoPair := by
  intro a ha x y hx hx' hy hy' hm
  obtain ⟨W,hw⟩ := all_good a ha
  have h (j : Fin 8) : pair a (restrict x) (restrict y) j = 0 :=
    (mix_pair a hx hx' hy hy' j).symm.trans (hm j)
  exact (vanish a W _ _ hw h).imp (lift_zero hx hx') (lift_zero hy hy')

end Poly.DirectSix.Series
