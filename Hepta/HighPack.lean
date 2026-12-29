module
public import Hepta.HighIndex
public import Hepta.HexFit

@[expose] public section
noncomputable section
namespace Hepta.Mirror
open Complex Jet
open scoped ComplexConjugate


/-- Place the reflection pair first, select two direct copies from the other
    three, and take the last aligned copy relative to the common center. -/
structure Hub where
  F : Frame
  high : 6<F.h
  x : Fin 3
  y : Fin 3
  z : Fin 3
  first : (F.P x).rev=false
  second : (F.P y).rev=false
  cover : ∀ i, i=x ∨ i=y ∨ i=z
  c : ℝ
  A : ℂ
  common : F.Common c A
  direct : F.unified → A≠conj A
  mixed : ¬F.unified → A+c≠0

namespace Frame
variable (F : Frame)

theorem two_direct : ∃ (G : Frame) (x y z : Fin 3), G.h=F.h ∧ G.m=F.m ∧
    (G.P x).rev=false ∧ (G.P y).rev=false ∧ (∀ i, i=x ∨ i=y ∨ i=z) := by
  by_cases hu : F.unified
  · obtain ⟨G,hg,hm,hh⟩ := F.direct_form hu
    exact ⟨G,0,1,2,hh,hm,hg _,hg _,by decide⟩
  obtain ⟨p⟩ := F.side hu
  have hx := (p.split p.x).1.mpr (.inl rfl)
  have hy := (p.split p.y).1.mpr (.inr rfl)
  cases hb : p.b
  · exact ⟨F,p.x,p.y,p.z,rfl,rfl,hx.trans hb,hy.trans hb,p.cover⟩
  exact ⟨F.exchange,p.x,p.y,p.z,F.exchange_h,F.exchange_m,
    by rw [exchange_sign,hx,hb];rfl,by rw [exchange_sign,hy,hb];rfl,p.cover⟩

theorem high_model (hh : 6<F.h) : ∃ M : Hub, M.F.h=F.h ∧ M.F.m=F.m := by
  obtain ⟨G,x,y,z,hg,hm,hx,hy,hz⟩ := F.two_direct
  have ht : 6<G.h := hg.symm ▸ hh
  obtain ⟨C,A,hc,hr,hu,hn⟩ := G.center_all ht
  have he := Complex.conj_eq_iff_re.mp hr.symm
  exact ⟨⟨G,ht,x,y,z,hx,hy,hz,C.re,A,by rwa [he],hu,by rwa [he]⟩,hg,hm⟩
end Frame

namespace Hub
variable (M : Hub) {j k : ℕ}

def rev := (M.F.P M.z).rev
def a := M.F.u M.x / M.F.u M.z
def b := M.F.u M.y / M.F.u M.z
def u := (M.F.u M.z)⁻¹
def p := (M.F.u M.z:ℂ)*M.A
def t := -M.A
def h := M.F.h

def order : Fin 5 → Fin 5 :=
  ![0,1,M.x.succ.succ,M.y.succ.succ,M.z.succ.succ]

theorem onto : Function.Surjective M.order := by
  intro i
  refine Fin.cases ⟨0,rfl⟩ (fun j => Fin.cases ⟨1,rfl⟩ (fun k => ?_) j) i
  rcases M.cover k with rfl|rfl|rfl
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

def perm := Equiv.ofBijective M.order (Finite.surjective_iff_bijective.mp M.onto)

def toW : Iso :=
  (rotation (M.F.u M.z)).toIsometryEquiv.trans (IsometryEquiv.addLeft M.p)

theorem toW_apply (z : ℂ) : M.toW z = M.p+(M.F.u M.z:ℂ)*z := rfl

def L : Layout 7 := (M.F.L.rebase M.toW).reindexTurn M.perm (one_pow 7 : (1:Circle)^7=1)

end Hub
end Hepta.Mirror


