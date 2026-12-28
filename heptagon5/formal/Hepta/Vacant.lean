module
public import Hepta.Pieces

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


def emptyCurve : Curve := ⟨2,0,0,[],![[.one],[],[],[],[],[]]⟩

theorem zeros {z : ℂ} (hz : IsPrimitiveRoot z 42)
    {A : Type} [CommRing A] [Algebra ℂ A] {X : A} {y : Fin 6 → A}
    (he : Curve.Realization emptyCurve z X y) (a : A) : a = 0 := by
  have he' := he.rule.vanish hz he.big (by decide)
  change X^0 = 0 at he'
  rw [pow_zero] at he'
  exact (mul_one a).symm.trans ((congrArg (a*·) he').trans (mul_zero _))

def monomial (i : Fin 6) : Term := .var i * .var i
def Vacant (eqs : List Term) : Prop :=
  ∃ m : Mac, m.check emptyCurve.chart (eqs.map Term.bottom) ∧ eqs.all Term.safe ∧
    ∀ i : Fin 6, m.covers (monomial i).bottom

theorem Vacant.absurd {z : ℂ} (hz : IsPrimitiveRoot z 42) {x : Fin 6 → ℂ}
    (hx : x≠0) {eqs} (r : Vacant eqs) (h : Valid z x eqs) : False := by
  obtain ⟨m,hr,hs,ht⟩ := r
  obtain ⟨A,_,_,X,y,hy⟩ := Curve.build hz (c:=emptyCurve) (by decide)
  have apply (u : Term) (hu : u.safe) : Pairing z x y u.bottom (u.ev z x) 0 := by
    obtain ⟨b,hb,_⟩ := Term.compile hz hy x u hu
    exact zeros hz hy b ▸ hb
  have he : ∀ p ∈ eqs.map Term.bottom, Pairing z x y p 0 0 := by
    intro p hp
    obtain ⟨t,t',rfl⟩ := List.mem_map.mp hp
    have hh := apply t (List.all_eq_true.mp hs t t')
    rwa [h t t'] at hh
  obtain ⟨f,hf⟩ := Mac.unique hz hy.curve he hr
  apply hx
  funext i
  have hg := Mac.imply hx hf (apply (monomial i) rfl) (ht i)
  rw [monomial,Term.ev_mul,Term.ev_var] at hg
  exact (mul_eq_zero.mp hg).elim id id

end Hepta.Pack

