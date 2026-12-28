module
public import Hepta.Sextic

@[expose] public section
noncomputable section
namespace Hepta.X42
open Function

variable {P : Frame 42}

structure Residue (s : Standard P) where
  f : P.lattice →+ E
  nz : f ≠ 0
  fixed : P.Fixed f s.r
  even : ∀ x, f (P.refl x) = f x

theorem Standard.residue (s : Standard P) : Nonempty (Residue s) := by
  obtain ⟨f,hn,hf,he⟩ := P.symmetric (a:=s.r) (b:=s.d) (p:=7) (n:=1) (q:=3)
    s.moves (by rw [pow_one,s.r_pow]) s.d_sq (by decide) (by decide)
  exact ⟨⟨f,hn,hf,he⟩⟩

namespace Residue
variable {s : Standard P} (u : Residue s)

def U := u.f.comp (P.spin s.d) - (5:E) • u.f
def V := u.f.comp (P.spin s.d⁻¹) - (5:E) • u.f

def pair (x : P.lattice) : E × E := (u.U x, u.V x)

theorem seven_mul (a : E) : 7*a = 0 := by rw [show (7:E) = 0 by decide,zero_mul]

theorem recover (x) (h : u.pair x = (0,0)) : u.f x = 0 := by
  simp [pair,U,V,s.inv_spin] at h
  apply (mul_eq_zero.mp (show 5*u.f x = 0 from ?_)).resolve_left (by decide)
  linear_combination h.1+h.2+2*seven_mul (u.f x)

theorem spin_d (x) :
    u.pair (P.spin s.d x) = (3*(u.pair x).1,5*(u.pair x).2) := by
  simp only [pair,U,V,Prod.mk.injEq,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.smul_apply,smul_eq_mul,s.inv_spin,s.spin_sq,map_sub]
  constructor
  · linear_combination 2*seven_mul (u.f x) - seven_mul (u.f (P.spin s.d x))
  · linear_combination 3*seven_mul (u.f x)

theorem spin_pow (x j) : u.pair (P.spin (s.d^j) x) =
    (3^j*(u.pair x).1,5^j*(u.pair x).2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',← P.spin_spin,spin_d,ih,pow_succ',pow_succ' (5:E),mul_assoc,mul_assoc]

theorem refl (x) : u.pair (P.refl x) = ((u.pair x).2,(u.pair x).1) := by
  have a (r) : u.f (P.spin r (P.refl x)) = u.f (P.spin r⁻¹ x) := by
    rw [← u.even (P.spin r _),P.refl_spin,P.refl_refl]
  simp [pair,U,V,a,u.even]

theorem spin_r (x t) : u.pair (P.spin (s.r^t) x) = u.pair x := by
  have a (d) : u.f (P.spin d (P.spin (s.r^t) x)) = u.f (P.spin d x) := by
    rw [P.spin_spin,mul_comm,← P.spin_spin,u.fixed.pow t _]
  simp [pair,U,V,a,u.fixed.pow t x]

theorem spin_view (x j z) :
    u.pair (P.spin (s.d^j*s.power z) x) = (3^j*(u.pair x).1,5^j*(u.pair x).2) := by
  rw [mul_comm,← P.spin_spin,Standard.power,spin_r,spin_pow]

@[simp] theorem pair_zero : u.pair 0 = (0,0) := by simp [pair]

def data : Six E :=
  let t := u.pair (P.shift (s.e 2))
  let w := u.pair (P.shift (s.e 3))
  let v := u.pair (P.shift (s.e 4))
  ⟨t.1,t.2,w.1,w.2,v.1,v.2⟩

theorem nonzero : u.data.Live := by
  rintro ⟨ha,hb,hc,hd,he,hf⟩
  have hz (i) : u.pair (P.shift i) = (0,0) := by
    obtain ⟨j,rfl⟩ := s.e.surjective i
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · rw [s.start,pair_zero]
    · rw [s.next,pair_zero]
    · exact Prod.ext ha hb
    · exact Prod.ext hc hd
    · exact Prod.ext he hf
  obtain ⟨v,i,hvi⟩ := P.detects u.nz
  obtain ⟨j,k,hjk⟩ := s.decompose v.2
  apply hvi
  apply u.recover
  rw [P.entry_def,← hjk,mul_comm,← P.spin_spin,spin_r,spin_pow]
  split <;> simp [refl,hz]

def project (p q : E) : P.lattice →+ E := p • u.U + q • u.V

theorem project_view (p q x j z) :
    u.project p q (P.spin (s.d^j*s.power z) x) = proj p q j (u.pair x).1 (u.pair x).2 := by
  change p * (u.pair _).1 + q * (u.pair _).2 = _
  rw [spin_view,proj,mul_assoc,mul_assoc]

end Residue
end Hepta.X42
