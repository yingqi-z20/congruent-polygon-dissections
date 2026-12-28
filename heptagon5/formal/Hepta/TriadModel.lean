module
public import Hepta.Launch

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


/-- Four direct copies and one reversed copy. The three direct angles
a, aω, aω² are prescribed, with no restrictions on their translations. -/
structure Model where
  a : Circle
  ω : Circle
  root : IsPrimitiveRoot (ω:ℂ) 3
  finite : IsOfFinOrder ((a:ℂ)^3)
  T : ℂ
  x : ℂ
  y : ℂ
  z : ℂ

namespace Model
variable (M : Model)

def q := orderOf ((M.a:ℂ)^3)
def m := 3*M.q
theorem qpos : 0 < M.q := M.finite.orderOf_pos
theorem mpos : 0 < M.m := Nat.mul_pos (by decide) M.qpos
instance : NeZero M.m := ⟨M.mpos.ne'⟩

def g : Fin 5 → Placement :=
  ![⟨false,1,M.T⟩,⟨true,1,0⟩,⟨false,M.a,M.x⟩,⟨false,M.a*M.ω,M.y⟩,⟨false,M.a*M.ω^2,M.z⟩]

def Fits (L : Layout 7) := ∀ i x, (M.g i).atPt x = L.f i x

theorem phase (i : Fin 5) : (M.g i).u^M.m = 1 := by
  have ha : M.a^M.m = 1 := by
    apply Subtype.ext
    rw [Circle.coe_pow,Circle.coe_one,m,pow_mul]
    exact pow_orderOf_eq_one _
  have hb : M.ω^M.m = 1 := by
    apply Subtype.ext
    rw [Circle.coe_pow,Circle.coe_one,m,pow_mul,M.root.pow_eq_one,one_pow]
  fin_cases i <;> simp [g,mul_pow,ha,hb,← pow_mul]
  rw [Nat.mul_comm,pow_mul,hb,one_pow]

def diagram : Diagram M.g M.m where
  origin := fun _ => 1
  normalized i := by rw [Gr.normCoeffs,div_one,M.phase]

variable {M} {L : Layout 7}
theorem Fits.realizes (h : M.Fits L) : L.realizes M.g := by
  intro i
  simp only [Placement.image_eq,Layout.part,show (M.g i).atPt = L.f i from funext (h i)]

theorem Fits.seven (h : M.Fits L) : 7 ∣ M.m := by
  apply Layout.Period.seven_dvd (L:=L)
  rw [Layout.period_iff h]
  exact fun i j _ => (M.phase i).trans (M.phase j).symm

theorem Fits.large (h : M.Fits L) : 8 ≤ 4*groups M.m := by
  have hd : 21 ∣ M.m :=
    (show 3*7 ∣ M.m from (show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd
      (dvd_mul_right 3 M.q) h.seven)
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr M.mpos) (Nat.totient_dvd_of_dvd hd)
  rw [show Nat.totient 21 = 12 by decide,groups_eq h.seven] at ht
  omega

variable (M)

theorem norm (j : ℕ) : ‖(M.a:ℂ)^j‖=1 := by simp

theorem unit (j : ℕ) : (M.a:ℂ)^j * conj ((M.a:ℂ)^j) = 1 := by
  rw [mul_conj',M.norm]; norm_num

theorem rev : conj (M.ω:ℂ) = (M.ω:ℂ)^2 := by
  rw [← inv_eq_conj (Circle.norm_coe _)]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ',M.root.pow_eq_one]

theorem cube : (M.ω:ℂ)^2+(M.ω:ℂ)+1=0 := by
  have h := M.root.pow_sub_one_eq (by decide)
  change (M.ω:ℂ)^2 = -∑ i ∈ Finset.range 2,(M.ω:ℂ)^i at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at h
  rw [h]; ring

def B := M.x + (M.ω:ℂ)*M.y + (M.ω:ℂ)^2*M.z

end Model
end Hepta.Triad
