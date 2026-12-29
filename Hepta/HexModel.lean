module
public import Hepta.AngleRoot

@[expose] public section
noncomputable section
namespace Hepta.Mirror
open Complex Jet
open scoped ComplexConjugate


structure Hex where
  F : Frame
  hh : F.h=6
  T : F.Triple
  p : ℂ
  ax : F.t T.x - T.η*p = conj (F.t T.x - T.η*p)
  by' : F.t T.y - conj (T.η:ℂ)*p = conj (F.t T.y - conj (T.η:ℂ)*p)

theorem Frame.hex {F : Frame} (hh : F.h=6) : Nonempty Hex := by
  obtain ⟨G,hg,⟨T⟩⟩ := F.choose_triple hh
  obtain ⟨p,hx,hy⟩ := T.normalized (G.t T.x) (G.t T.y)
  exact ⟨G,hg,T,p,hx,hy⟩

namespace Hex
variable (M : Hex) {j k : ℕ}

def r : Circle := M.T.η
def u : Circle := (M.F.u M.T.z)⁻¹
def A := M.F.t M.T.x - (M.r:ℂ)*M.p
def B := M.F.t M.T.y - conj (M.r:ℂ)*M.p
def C := M.F.t M.T.z - M.p
def a := -(M.u:ℂ)*M.p
def rev := (M.F.P M.T.z).rev
def m := M.F.m

theorem pos : 0 < M.m := M.F.mpos
instance : NeZero M.m := ⟨M.pos.ne'⟩
theorem realA : conj M.A=M.A := M.ax.symm
theorem realB : conj M.B=M.B := M.by'.symm
theorem prim : IsPrimitiveRoot (M.r:ℂ) 6 := M.T.primitive
theorem rs : (M.r:ℂ)+conj (M.r:ℂ)=1 := M.T.sum
theorem rs' : conj (M.r:ℂ) = 1 - (M.r:ℂ) := eq_sub_of_add_eq' M.rs
theorem dif : (M.r:ℂ)-conj (M.r:ℂ) ≠ 0 := M.T.diff

theorem six_dvd : 6∣M.m := by rw [← M.hh,m,M.F.mul]; exact dvd_mul_right .. 
theorem sevens : 7∣M.m := M.F.L.seven_dvd_order
theorem large : 84 ≤ M.m := by
  have hd := Nat.lcm_dvd M.sevens M.six_dvd
  change 42 ∣ M.m at hd
  have : 63 ≤ M.m := M.F.large
  omega

theorem period : M.m ∣ j ↔ 6 ∣ j ∧ M.u^j=1 := by
  rw [m,M.F.period_iff,u,inv_pow,inv_eq_one]
  constructor
  · intro h
    have ht := (M.F.flat (j:=j)).mpr (fun i => (h 0).trans (h i).symm)
    exact ⟨M.hh ▸ ht,h M.T.z⟩
  rintro ⟨hd,hz⟩ i
  have ht := (M.F.flat (j:=j)).mp (by rw [M.hh]; exact hd)
  exact (ht i).symm.trans ((ht _).trans hz)

theorem periodC : M.m ∣ j ↔ 6 ∣ j ∧ (M.u:ℂ)^j=1 := by
  rw [M.period,← Circle.coe_pow,← Circle.coe_one,Circle.coe_inj]

theorem hm : (M.u:ℂ)^42 ≠ 1 := by
  intro e
  have := Nat.le_of_dvd (by decide : 0<42) (M.periodC.mpr ⟨by decide,e⟩)
  have := M.large
  omega

def g : Fin 5 → Placement :=
  ![⟨false,M.u,M.a⟩,⟨true,M.u⁻¹,conj M.a⟩,
    ⟨false,M.r,M.A⟩,⟨false,M.r⁻¹,M.B⟩,⟨M.rev,1,swapConj M.rev M.C⟩]

def order : Fin 5 → Fin 5 :=
  ![0,1,M.T.x.succ.succ,M.T.y.succ.succ,M.T.z.succ.succ]

theorem onto : Function.Surjective M.order := by
  intro i
  refine Fin.cases ⟨0,rfl⟩ (fun j => Fin.cases ⟨1,rfl⟩ (fun k => ?_) j) i
  rcases M.T.cover k with rfl|rfl|rfl
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

def perm := Equiv.ofBijective M.order (Finite.surjective_iff_bijective.mp M.onto)

def toW : Iso :=
  (rotation (M.F.u M.T.z)).toIsometryEquiv.trans (IsometryEquiv.addLeft M.p)

theorem toW_apply (z : ℂ) : M.toW z = M.p+(M.F.u M.T.z:ℂ)*z := rfl

def L : Layout 7 := (M.F.L.rebase M.toW).reindexTurn M.perm (one_pow 7 : (1:Circle)^7=1)

end Hex
end Hepta.Mirror

