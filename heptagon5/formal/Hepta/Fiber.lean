module
public import Hepta.Mirror

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset
/-! Specialization of a homogeneous system over the group ring.
Taking the first surviving moment in the fibers avoids the possible loss
of a nonzero vector under evaluation of some of its variables at one. -/
namespace Fiber

def slice (p : ℂ →+ ℂ) (z : ℂ) (M : Mass) (x : ℂ) : ℤ :=
  if p x = z then M.coeff x else 0

theorem finite (p : ℂ →+ ℂ) (z : ℂ) (M : Mass) : HasFiniteSupport (slice p z M) :=
  M.coeff.hasFiniteSupport.subset (by
    intro x h he
    apply h
    simp [slice,show M.coeff x = 0 from he])

def read (p : ℂ →+ ℂ) (k : ℕ) (z : ℂ) : Mass →+ ℂ where
  toFun M := moment k (slice p z M)
  map_zero' := by simp [show slice p z 0 = 0 from funext (by simp [slice])]
  map_add' M N := by
    rw [show slice p z (M+N) = slice p z M + slice p z N from
      funext (fun x => by simp [slice]; split <;> simp),moment_add (finite ..) (finite ..)]

theorem finite_read (p : ℂ →+ ℂ) (k : ℕ) (M : Mass) :
    HasFiniteSupport (fun z => read p k z M) := by
  apply (M.coeff.support.finite_toSet.image p).subset
  intro z hz
  by_contra hn
  have hs : slice p z M = 0 := by
    funext a
    change (if p a = z then M.coeff a else 0) = 0
    split_ifs with h
    · by_contra e
      exact hn ⟨a,Finsupp.mem_support_iff.mpr e,h⟩
    · rfl
  exact hz ((congrArg (moment k) hs).trans (moment_zero k))

theorem nonzero {w : Circle → Mass} (p : ℂ →+ ℂ) (h : w ≠ 0) :
    ∃ k, ∃ y z, read p k z (w y) ≠ 0 := by
  by_contra! hn
  apply h
  funext y
  apply AddMonoidAlgebra.ext
  ext x
  have e := moment_eq_zero (finite p (p x) (w y)) (fun j => hn j y (p x))
  simpa [slice] using congrFun e x

theorem shift (p : ℂ →+ ℂ) (M : Mass) (t z : ℂ) (k : ℕ)
    (h : ∀ j < k, ∀ u, read p j u M = 0) :
    read p k z (X t * M) = read p k (z-p t) M := by
  have he : slice p z (X t * M) = fun x => slice p (z-p t) M (x-t) := by
    funext x
    simp [slice,shift_coeff,map_sub]
  exact (congrArg (moment k) he).trans
    (moment_shift (finite p (z-p t) M) (fun j hj => h j hj _) t)

theorem sign (p : ℂ →+ ℂ) (k : ℕ) (z : ℂ) (b : Bool) (M : Mass) :
    read p k z (signTerm b M) = signTerm b (read p k z M) := by
  cases b <;> simp [signTerm]

end Fiber
end Hepta
