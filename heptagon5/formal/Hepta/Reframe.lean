module
public import Hepta.FrameRank

@[expose] public section
noncomputable section
namespace Hepta
open Function Matrix Finset Complex
open scoped ComplexConjugate

variable {m : ℕ}

def Deck.view (w : Circle) (v : Deck m) : ℂ →+ ℂ :=
  (AddMonoidHom.mul (v.2.val:ℂ)).comp (tilt w v.1)

def Deck.change (b : Bool) (v : Deck m) : Deck m := (v.1 ^^ b,v.2)

theorem Deck.change_twice (b : Bool) (v : Deck m) : Deck.change b (Deck.change b v) = v := by
  obtain ⟨a,y⟩ := v
  cases a <;> cases b <;> rfl

theorem Frame.compose (P : Frame m) (v : Deck m) (i) (x) :
    Deck.view P.axis v (P.linear i x) = Deck.view P.axis (P.move i v) x := by
  obtain ⟨a,y⟩ := v
  cases a <;> cases hi : P.rev i <;>
    simp [linear,Deck.view,move,tilt,hi,mirrorAt_mul,mul_assoc]

namespace Diagram
variable {L : Layout 7} {g : Fin 5 → Placement} (D : Diagram g m)

/-- Reorder the two column classes and change the two origins independently.
The physical region and the lattice are not assumed to have fixed centers. -/
def adjusted (b : Bool) (x y : ℂ) : Frame m where
  axis := D.axis
  rev i := (g i).rev ^^ b
  dir := D.coeff
  t i := (g i).t - y - ((D.coeff i).val:ℂ) * tilt D.axis ((g i).rev ^^ b) x

theorem adjust_t (b x y i) :
    (D.adjusted b x y).t i = (g i).t - y - (D.adjusted b x y).linear i x := rfl

theorem adjust_move (b x y i v) :
    Deck.change b ((D.adjusted b x y).move i v) = D.perm i v := by
  obtain ⟨a,u⟩ := v
  cases a <;> cases b <;> cases h : (g i).rev <;> simp [Deck.change,Frame.move,adjusted,h,
    perm,Equiv.prodShear]

theorem adj_vec (i v) : Deck.view D.axis v (g i).t = (g i).vec (D.row v) := by
  obtain ⟨a,u⟩ := v
  cases a <;> simp [Deck.view,tilt,mirrorAt_apply,row,Placement.vec,vect,mul_assoc]

theorem adjust_exp (b x y i v) :
    let P := D.adjusted b x y
    P.val v i + Deck.view P.axis (P.move i v) x =
      Deck.view D.axis v (-y) + (g i).vec (D.row v) := by
  dsimp only
  rw [← Frame.compose]
  change Deck.view D.axis v ((D.adjusted b x y).t i) +
    Deck.view D.axis v ((D.adjusted b x y).linear i x) = _
  rw [adjust_t,map_sub,map_sub,map_neg,adj_vec]
  abel

variable [NeZero m]

def transport (b : Bool) (x : ℂ) : (Deck m → Frac) →ₗ[Frac] (Deck m → Frac) where
  toFun f v := intoFrac (X (Deck.view D.axis v x)) * f (Deck.change b v)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

omit [NeZero m] in
theorem transport_injective (b x) : Injective (D.transport b x) := by
  intro f g he
  funext v
  have hh := congrFun he (Deck.change b v)
  simp only [transport,LinearMap.coe_mk,AddHom.coe_mk,Deck.change_twice] at hh
  exact mul_left_cancel₀ ((X_unit _).map intoFrac).ne_zero hh

theorem transport_eval (b x y) (f : Deck m → Frac) (v) :
    let P := D.adjusted b x y
    (P.matrix.map (Lat.frac P.lattice) *ᵥ D.transport b x f) v =
      intoFrac (X (Deck.view D.axis v (-y))) * (D.matrix.map intoFrac *ᵥ f) v := by
  dsimp only
  rw [Frame.matrix_apply]
  have h : (D.matrix.map intoFrac *ᵥ f) v = ∑ i, intoFrac (X ((g i).vec (D.row v))) * f (D.perm i v) := by
    classical
    simp only [matrix,Matrix.map_apply,Matrix.of_apply,Matrix.mulVec,dotProduct,
      map_sum,apply_ite intoFrac,map_zero,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  rw [h,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Lat.frac_mon]
  simp only [transport,LinearMap.coe_mk,AddHom.coe_mk,adjust_move,← mul_assoc,← map_mul,X_mul]
  exact congrArg (fun z => intoFrac (X z) * f (D.perm i v)) (D.adjust_exp b x y i v)

theorem lower_adjusted (hg : L.realizes g) (h₇ : 7 ∣ m) (b x y) :
    (D.adjusted b x y).lower := by
  let P := D.adjusted b x y
  let A := D.matrix.map intoFrac
  let B := P.matrix.map (Lat.frac P.lattice)
  let U := LinearMap.ker A.mulVecLin
  let V := LinearMap.ker B.mulVecLin
  have ht (f : U) : D.transport b x f.val ∈ V := by
    have h : A *ᵥ f.val = 0 := f.property
    change B *ᵥ D.transport b x f.val = 0
    funext v
    exact (D.transport_eval b x y f.val v).trans (by change _ * (A *ᵥ f.val) v = _; rw [h]; exact mul_zero _)
  let u : U →ₗ[Frac] V := ((D.transport b x).comp U.subtype).codRestrict V ht
  have hi : Injective u := by
    intro f g h
    exact Subtype.ext (D.transport_injective b x (congrArg Subtype.val h))
  exact (kernel_bounds.{0} D hg h₇).1.trans (LinearMap.finrank_le_finrank_of_injective hi)

end Diagram
end Hepta

