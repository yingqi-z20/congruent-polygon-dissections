module
public import Hepta.Quartic

@[expose] public section
noncomputable section
namespace Hepta.Q28
open Function

variable {P : Frame 28}

structure Residue (s : Standard P) where
  f : P.lattice →+ E
  nz : f ≠ 0
  fixed : P.Fixed f s.r
  even : ∀ x, f (P.refl x) = f x

theorem Standard.residue (s : Standard P) : Nonempty (Residue s) := by
  obtain ⟨f,hn,hf,he⟩ := P.symmetric (a:=s.r) (b:=s.d) (p:=7) (n:=1) (q:=2)
    s.moves (by rw [pow_one,s.r_pow]) s.quarter_sq (by decide) (by decide)
  exact ⟨⟨f,hn,hf,he⟩⟩

namespace Residue
variable {s : Standard P} (u : Residue s)

def pair (x : P.lattice) : E × E := (u.f x, -u.f (P.spin s.d x))

theorem spin_d (x) :
    u.pair (P.spin s.d x) = (-(u.pair x).2,(u.pair x).1) := by
  simp [pair,s.spin_sq]

theorem spin_pow (x j) : u.pair (P.spin (s.d^j) x) =
    rot (u.pair x).1 (u.pair x).2 j := by
  induction j with
  | zero => rw [pow_zero,P.spin_one,rot]
  | succ j ih =>
    rw [pow_succ',← P.spin_spin,spin_d,ih,rot]

theorem refl (x) : u.pair (P.refl x) = ((u.pair x).1,-(u.pair x).2) := by
  have hh : u.f (P.spin s.d (P.refl x)) = -u.f (P.spin s.d x) := by
    rw [← u.even (P.spin s.d _),P.refl_spin,P.refl_refl,s.inv_spin,map_neg]
  simp only [pair,u.even,hh]

theorem spin_r (x t) : u.pair (P.spin (s.r^t) x) = u.pair x := by
  rw [pair,pair,u.fixed.pow t _,P.spin_spin,mul_comm,← P.spin_spin,u.fixed.pow t _]

theorem spin_view (x j z) :
    u.pair (P.spin (s.d^j*s.power z) x) = rot (u.pair x).1 (u.pair x).2 j := by
  rw [mul_comm,← P.spin_spin,Standard.power,spin_r,spin_pow]

@[simp] theorem pair_zero : u.pair 0 = (0,0) := by simp [pair]

theorem pair_axis0 :
    u.pair (P.shift (s.e 3)) = (u.f (P.shift (s.e 3)),0) := by
  have he := u.refl (P.shift (s.e 3))
  rw [s.axis0] at he
  let z := (u.pair (P.shift (s.e 3))).2
  have hz : z = -z := congrArg Prod.snd he
  have h : z = 0 := (mul_eq_zero.mp (show (2:E)*z=0 by rw [two_mul,← sub_neg_eq_add,← hz,sub_self])).resolve_left
    (by decide)
  exact Prod.ext rfl h

theorem pair_axis1 :
    u.pair (P.shift (s.e 4)) = (u.f (P.shift (s.e 4)),u.f (P.shift (s.e 4))) := by
  have he := u.spin_d (P.refl (P.shift (s.e 4)))
  rw [s.axis1,u.refl] at he
  have h := congrArg Prod.snd he
  exact Prod.ext rfl h

def data : Data :=
  let t := u.pair (P.shift (s.e 1))
  let w := u.pair (P.shift (s.e 2))
  ⟨t.1,t.2,w.1,w.2,u.f (P.shift (s.e 3)),u.f (P.shift (s.e 4))⟩

theorem nonzero : u.data.Nonzero := by
  rintro ⟨ha,hb,hc,hd,he,hf⟩
  have hz (i) : u.pair (P.shift i) = (0,0) := by
    obtain ⟨j,rfl⟩ := s.e.surjective i
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · rw [s.start,pair_zero]
    · exact Prod.ext ha hb
    · exact Prod.ext hc hd
    · rw [pair_axis0]
      exact Prod.ext he rfl
    · rw [pair_axis1]
      exact Prod.ext hf hf
  obtain ⟨v,i,hvi⟩ := P.detects u.nz
  obtain ⟨j,k,hjk⟩ := s.decompose v.2
  apply hvi
  have hh (x : P.lattice) (hx : u.pair x = (0,0)) : u.pair (P.spin v.2 x) = (0,0) := by
    rw [← hjk,mul_comm,← P.spin_spin,spin_r,spin_pow,hx]
    have h0 := u.spin_pow 0 j
    simpa only [map_zero,pair_zero] using h0.symm
  apply congrArg Prod.fst (show u.pair (P.entry v i) = (0,0) from ?_)
  rw [P.entry_def]
  apply hh
  split
  · rw [refl,hz,neg_zero]
  · exact hz _

def project : P.lattice →+ E := u.f - (2:E) • (u.f.comp (P.spin s.d))

theorem project_pair (x) : u.project x = (u.pair x).1 + 2*(u.pair x).2 := by
  simp [project,pair,sub_eq_add_neg]

theorem project_view (x j z) :
    u.project (P.spin (s.d^j*s.power z) x) = proj (u.pair x).1 (u.pair x).2 j := by
  rw [project_pair,spin_view,proj]

end Residue
end Hepta.Q28

