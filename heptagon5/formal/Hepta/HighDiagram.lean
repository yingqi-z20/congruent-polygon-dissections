module
public import Hepta.HighOrbit
public import Hepta.SieveSpace

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

def g : Fin 5 → Placement :=
  ![⟨false,M.u,M.t⟩,⟨true,M.u⁻¹,conj M.t⟩,
    ⟨false,M.a,M.c⟩,⟨false,M.b,M.c⟩,⟨M.rev,1,M.c⟩]

theorem fit (i) (z : ℂ) : (M.g i).atPt z=M.L.f i z := by
  fin_cases i
  · exact (M.single z).symm
  · change conj M.t + ((M.u⁻¹:Circle):ℂ)*conj z=M.L.f 1 z
    rw [M.paired,M.single,map_add,map_mul,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)]
  · exact (M.left z).symm
  · exact (M.right z).symm
  · change (M.c:ℂ)+((1:Circle):ℂ)*swapConj M.rev z=M.L.f 4 z
    rw [M.third,Circle.coe_one,one_mul]
    cases M.rev <;> simp

theorem realizes : M.L.realizes M.g := by
  intro i
  simp only [Placement.image_eq,Layout.part,show (M.g i).atPt=M.L.f i from funext (M.fit i)]

theorem turn (i : Fin 5) : (M.g i).u^M.F.m=1 := by
  obtain ⟨hd,hu⟩ := M.period.mp (dvd_refl _)
  obtain ⟨ha,hb⟩ := M.rel.mp hd
  fin_cases i <;> simp [g,hu,ha,hb]

def D : Diagram M.g M.F.m where
  origin _ := 1
  normalized i := by simpa [normCoeffs] using M.turn i

theorem axis : M.D.axis=1 := by simp [D,Diagram.axis]

theorem plain_coeff (i) : xy (M.D.coeff i) = ((M.g i).u:ℂ) := by
  simp [D,xy,Diagram.coeff,normCoeffs]

theorem phase (b i) : xy (M.D.freq b i)=swapConj b (M.g i).u := by
  cases b
  · rw [Diagram.freq,ite_eq_right (by decide),M.plain_coeff]; rfl
  rw [Diagram.freq,ite_eq_left rfl,show xy (M.D.coeff i)⁻¹ = conj (xy (M.D.coeff i))
      by rw [xy_conj]; rfl,M.plain_coeff]
  rfl

theorem shift (b i) : M.D.trans b i=swapConj b (M.g i).t := by
  cases b <;> simp [Diagram.trans,Diagram.row,M.axis,Placement.vec,vect]

def power (j : ℕ) := (M.u:ℂ)^j

def center (j : ℕ) (b : Bool) :=
  if b then if M.rev then (1:ℂ) else 0
  else (M.a:ℂ)^j+(M.b:ℂ)^j + if M.rev then 0 else 1

theorem rows (j) (b : Bool) :
    swapConj b (M.D.sumAt j b) = M.power j + M.center j b := by
  simp only [Diagram.sumAt,part,sum_filter,Diagram.values,show ∀ i, ((M.D.coeff i).val:ℂ) =
    ((M.g i).u:ℂ) from M.plain_coeff,Fin.sum_univ_five]
  cases b <;> cases hr : M.rev <;>
    simp [g,hr,center,power,inv_eq_conj (Circle.norm_coe _)] <;> ring

end Hepta.Mirror.Hub

