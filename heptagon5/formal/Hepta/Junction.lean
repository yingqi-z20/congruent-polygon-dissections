module
public import Hepta.FrameRows

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


structure Junction where
  a : Fin 5
  b : Fin 5
  d : Fin 5
  rev : Bool

namespace Junction

def goals (j : Junction) : List Term :=
  let u := Term.root 7
  let v := Term.root 35
  let a := shift j.a false
  let b := shift j.b false
  let d := shift j.d j.rev
  let r := (u-v) * (a-shift j.a true) - v*(b-a) - u*(shift j.b true-shift j.a true)
  let q := (u-v) * (d-a) - (1-v)*(b-a)
  [r*r,q*q]

def fits (j : Junction) (L : Layout 7) (z : ℂ) : Prop :=
  ∃ (c : ℝ) (p : ℂ), L.f j.a 0 = c + z^35*p ∧ L.f j.b 0 = c + z^7*p ∧
    swapConj j.rev (L.f j.d 0) = c + p

theorem solve {u v a b d : ℂ} (hv : v = conj u) (he : u ≠ v)
    (hr : (u-v)*(a-conj a) - v*(b-a) - u*(conj b-conj a) = 0)
    (hq : (u-v)*(d-a) - (1-v)*(b-a) = 0) :
    ∃ (c : ℝ) (p : ℂ), a = c + v*p ∧ b = c + u*p ∧ d = c+p := by
  have hu : conj v = u := by rw [hv,conj_conj]
  let p := (b-a)/(u-v)
  let C := a-v*p
  have hp : (u-v)*p = b-a := mul_div_cancel₀ _ (sub_ne_zero.mpr he)
  have hc : (v-u)*conj p = conj b-conj a := by
    simpa only [map_mul,map_sub,hu,← hv] using congrArg (conj : ℂ → ℂ) hp
  have hc' : conj C = C := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    rw [show conj C=conj a-u*conj p by rw [show C=a-v*p by rfl,map_sub,map_mul,hu]]
    unfold C
    linear_combination -hr + v*hp + u*hc
  have hre : (C.re:ℂ) = C := by
    apply Complex.ext
    · rfl
    · have hh := congrArg Complex.im hc'
      simp only [conj_im] at hh
      rw [ofReal_im]; linarith
  refine ⟨C.re,p,?_⟩
  rw [hre]
  unfold C
  refine ⟨by ring,by linear_combination -hp,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  linear_combination hq - (1-v)*hp

theorem extract {L : Layout 7} {z : ℂ} {w : Run} {j : Junction} (h : Pose L z w)
    (g : Valid z (shifts L) j.goals) : j.fits L z := by
  have hv : z^35 = conj (z^7) := by
    rw [← invert_pow h.prim,← pow_mod_eq h.prim.pow_eq_one (41*7)]
  have he : z^7 ≠ z^35 := fun e => by
    have := h.prim.pow_inj (i:=7) (j:=35) (by decide) (by decide) e
    contradiction
  simp only [Valid,goals,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    Term.ev_mul,Term.ev_sub,Term.ev_root,Term.ev_one,Read.shift_ev h,swapConj_false,
    swapConj_true,mul_eq_zero,or_self] at g
  exact solve hv he g.1 g.2

theorem zero {z : ℂ} (j : Junction) : Valid z 0 j.goals := by
  have hh (i : Fin 5) (b : Bool) : (shift i b).ev z 0 = 0 := by
    fin_cases i <;> cases b <;> rfl
  simp [Valid,goals,hh]

def trimmed (r : Rates) (short : Bool) (i : Fin 7) : List Term :=
  if short then r.common ++ r.square i else r.system i

def proofFor (b : Frame) (v u : List Term) : Prop :=
  ∃ k m, u.all b.test ∧ b.rankOK k m (u.map Term.bottom) ∧ v.all (fun t => m.covers t.bottom)

theorem verified {b : Frame} {r : Rates} {short : Bool} {j : Junction}
    (hr : r.good) (hb : b.check) (ht : j.goals.all b.test)
    (hc : ∀ i, proofFor b j.goals (trimmed r short i))
    {L : Layout 7} {z : ℂ} (h : Pose L z r.row) : j.fits L z := by
  apply extract h
  by_cases hx : shifts L = 0
  · rw [hx]; exact zero j
  obtain ⟨i,hi⟩ := (Rates.readable hr h).system
  have hu : Valid z (shifts L) (trimmed r short i) := by
    unfold trimmed
    split
    · exact (valid_append.mp hi).1
    · exact hi
  obtain ⟨k,m,hs,hm,hv⟩ := hc i
  exact Frame.imply h.prim hx hb hs ht hm hv hu

end Junction
end Hepta.Pack
