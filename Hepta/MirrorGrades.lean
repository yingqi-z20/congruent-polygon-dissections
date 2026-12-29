module
public import Hepta.SignedGrades

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Finset

/-! Eliminate the remaining common nonzero grade in the mirror case
by comparing the two odd powers seven and twenty-one. -/

theorem At.sum {ι : Type*} (s : Finset ι) {f : ι → R} {a}
    (h : ∀ i, At (f i) a) : At (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact at_zero _
  | @insert x s hh ih => rw [sum_insert hh]; exact (h x).add ih

theorem self_N (x : R) : dagger (N x) = N x := by
  rw [N,map_mul,dagger_dagger,mul_comm]

private theorem collapse {A B : R} {a : ℚ} (ha : a ≠ 0)
    (hA : At (A-1) a) (hB : At (dagger B-1) a)
    (hd : N A - N B ∣ A - dagger B) : A = dagger B := by
  by_contra hn
  have hx : At (A-dagger B) a := by simpa using hA.sub hB
  have hu := isUnit_of_dvd_unit hd (hx.unit (sub_ne_zero.mpr hn))
  have hz := at_zero_of_self hu (by rw [map_sub,self_N,self_N])
  have he : N A - N B = (A - dagger B) + dagger (A - dagger B) +
      (N (A-1) - N (dagger B-1)) := by
    simp only [N,map_sub,map_one,dagger_dagger]
    ring
  have hh := congrArg (takeAt a) he
  rw [hz.skip ha,map_add,map_add,hx.get,hx.dag.skip (fun e => ha (by linarith)),
    (hA.norm.sub hB.norm).skip ha,add_zero,add_zero] at hh
  exact hn (sub_eq_zero.mp hh.symm)

variable {q : Fin 3 → Placement} {τ : Weight} {a : ℚ} {d : Rate} {L : Layout 7}

def plusTerm (τ : Weight) (v : Placement) := if v.rev = false then τ v.u else 0
def minusTerm (τ : Weight) (v : Placement) := if v.rev = true then τ v.u else 0

theorem collapse_three (ha : a ≠ 0) (hg : ∀ i, At (signed τ (q i)) a)
    (hd : divides (Mirror.pack q) τ) :
    ∑ i : Fin 3, signed τ (q i) = 0 := by
  have hp (i) : At (plusTerm τ (q i)) a := by
    cases hh : (q i).rev
    · simpa [signed,plusTerm,hh] using hg i
    · simpa [plusTerm,hh] using at_zero a
  have hn (i) : At (dagger (minusTerm τ (q i))) a := by
    cases hh : (q i).rev
    · simpa [minusTerm,hh] using at_zero a
    · simpa [signed,minusTerm,hh] using (hg i).neg
  rw [← triple,signed_sum,sub_eq_zero]
  apply collapse ha _ _ hd
  · have hh : block (Mirror.pack q) τ false = ∑ i, plusTerm τ (Mirror.pack q i) := by
      rw [block,part,sum_filter]
      rfl
    rw [hh,Mirror.pack_sum]
    simpa [plusTerm,Mirror.one,Mirror.flip] using At.sum univ hp
  · have hh : block (Mirror.pack q) τ true = ∑ i, minusTerm τ (Mirror.pack q i) := by
      rw [block,part,sum_filter]
      rfl
    rw [hh,Mirror.pack_sum]
    simpa [minusTerm,Mirror.one,Mirror.flip,map_sum] using At.sum univ hn

theorem mirror_uniform (h : L.realizes (Mirror.pack q)) (d : Rate) :
    constantGrades (Mirror.pack q) d := by
  by_contra hh
  obtain ⟨a,ha,he⟩ := shared_grade h hh
  let τ := (wave d 1)^7
  have hp (y) : Pulse (τ y) := (wave_pulse d 1 y).pow 7
  have ho : τ (-1) = -1 := by rw [show τ = _ from rfl,MonoidHom.pow_apply,wave_neg,pow_one,
    Odd.neg_pow (by decide : Odd 7),one_pow]
  have ht : trivialSeven τ := seven_trivial _
  have hg (i) : At (signed τ (q i)) (7*a) := by
    rw [signed_pow _ (by decide : Odd 7)]
    simpa [he] using powered_at (signed_at d 1 (q i)) 7
  have hf := collapse_three (mul_ne_zero (by norm_num : (7:ℚ) ≠ 0) ha) hg (odd_divides h hp ht ho)
  have hp' (y) : Pulse ((τ^3) y) := (hp y).pow 3
  have ho' : (τ^3) (-1) = -1 := by rw [MonoidHom.pow_apply,ho,Odd.neg_pow (by decide : Odd 3),one_pow]
  have ht' : trivialSeven (τ^3) := by
    intro y hy
    rw [MonoidHom.pow_apply,ht y hy,one_pow]
  have hg' (i) : At (signed (τ^3) (q i)) (3*(7*a)) := by
    rw [signed_pow _ (by decide : Odd 3)]
    simpa using powered_at (hg i) 3
  have hf' := collapse_three (by positivity : (3*(7*a):ℚ) ≠ 0) hg' (odd_divides h hp' ht' ho')
  simp only [signed_pow _ (by decide : Odd 3)] at hf'
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,← add_assoc] at hf hf'
  exact triangle_cube_ne (signed_pulse hp _) (signed_pulse hp _) (signed_pulse hp _) hf hf'

end Hepta.Gr
