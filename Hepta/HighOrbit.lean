module
public import Hepta.HighPlace

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal Q42
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso) (d : Circle) (b : Bool)


def occ (g : Iso) (d : Circle) :=
  M.q w g (d/M.a) false + M.q w g (d/M.b) false + M.q w g d M.rev

theorem balance :
    M.occ w g d = M.q w g (d*M.a) true + M.q w g (d*M.b) true + M.q w g d (!M.rev) := by
  have h := (M.law w g d false).trans (M.law w g d true).symm
  have hh := Nat.add_right_cancel (Nat.add_right_cancel h)
  simpa [occ,slide] using hh

theorem full :
    M.occ w g d + M.outsider w g d false + M.outsider w g d true = M.lamp w g d := by
  simpa [occ,slide] using M.law w g d false

theorem occ_bound : M.occ w g d ≤ 1 := by
  have he := M.full w g d
  have hu : M.lamp w g d ≤ 1 := Bool.toNat_le _
  omega

theorem q_bound : M.q w g d b ≤ 1 := Bool.toNat_le _

theorem hit (hh : 0<M.occ w g d) : (M.c:ℂ)+d*g p∈Hepta.frame 7 1 := by
  have he := M.full w g d
  have hu : M.lamp w g d ≠ 0 := by omega
  have h : w.mother (M.place g d false) := by simpa [lamp,inside] using hu
  exact w.weak _ h

theorem carries (hh : 0<M.q w g d b) : swapConj b ((d:ℂ)*g p) ∈ M.L.P := by
  have he : w.piece (sample g d b) := by simpa [q,present] using hh.ne'
  rw [← sample_apply]
  exact M.L.shape.closed.mem_of_tendsto
    ((sample g d b).continuous.continuousAt.mono_left w.near) he

theorem outsider_part (hh : 0<M.outsider w g d b) : M.place g d b p ∈ M.L.part 0 := by
  have he : w.piece ((M.place g d b).trans (M.L.f 0).symm) := by
    simpa [outsider,present] using hh.ne'
  exact (M.L.region _).closed.mem_of_tendsto
    ((M.place g d b).continuous.continuousAt.mono_left w.near) ((w.label _ _).mp he)

theorem seed_occ (hp : ¬M.pair p) : M.occ w M.atRoot 1=1 := by
  have hf : M.outsider w M.atRoot 1 false=0 := by
    by_contra! hn
    have he := M.outsider_part w M.atRoot 1 false (Nat.pos_of_ne_zero hn)
    rw [M.id_site] at he
    exact hp (.inl he)
  have ht : M.outsider w M.atRoot 1 true=0 := by
    by_contra! hn
    obtain ⟨x,hx,he⟩ := M.outsider_part w M.atRoot 1 true (Nat.pos_of_ne_zero hn)
    apply hp
    right
    refine ⟨x,hx,?_⟩
    rw [M.paired,he,place_apply,atRoot_apply,Circle.coe_one,one_mul,add_sub_cancel,
      swapConj_true,conj_conj]
  have hh := M.full w M.atRoot 1
  simpa [hf,ht,lamp,M.id_site,inside,w.root] using hh

theorem forks (hh : M.q w g d false=1) :
    M.occ w g d=1 ∧ M.occ w g (d*M.a)=1 ∧ M.occ w g (d*M.b)=1 := by
  have ha := M.occ_bound w g (d*M.a)
  have hb := M.occ_bound w g (d*M.b)
  have h₀ := M.occ_bound w g d
  refine ⟨?_,?_,?_⟩
  · cases hv : M.rev
    · rw [occ,hv,hh] at h₀ ⊢
      omega
    · rw [M.balance,hv,Bool.not_true,hh] at h₀ ⊢
      omega
  · rw [occ,mul_div_cancel_right,hh] at ha ⊢
    omega
  · rw [occ,mul_div_cancel_right,hh] at hb ⊢
    omega

end Hepta.Mirror.Hub

