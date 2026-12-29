module
public import Hepta.PetalStates

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


namespace Fan
variable {L : Layout 7} {n : ℕ} {x : ℂ} (F : Fan L n) (w : Germ L x)

def walk : Path → Iso
  | .origin => IsometryEquiv.refl ℂ
  | .next p e =>
    (F.site (walk p) e.k e.mirror).trans (if e.fwd then F.g else F.g.symm)

def states (p : Path) := F.snapshot w (F.walk p)

theorem world : World n (F.states w) := by
  refine ⟨F.pos,fun p => F.local_law w (F.walk p),?_,?_⟩
  · simp [states,snapshot,walk,inside,w.root]
  · rintro p ⟨f,b,k⟩ hk
    change k<n at hk
    cases f
    · change (F.snapshot w _).a 0 = (F.snapshot w _).q (idx n b k)
      rw [q_term _ _ _ _ _ hk]
      simp [snapshot,walk]
    · change (F.snapshot w (F.walk (p.next ⟨true,b,k⟩))).q (idx n false 0) = _
      rw [q_term _ _ _ _ _ F.pos]
      have hg (m : Iso) : (m.trans F.g).trans F.g.symm = m := by
        ext z : 1
        simp
      cases b <;> simp [State.word,states,snapshot,walk,hg]

theorem rules {t : Script} (ht : Complete n (table n)) (h : t.accept n)
    (hl : ∀ o ∈ t.needs .origin, o.Valid (F.states w)) : False :=
  Script.sound ht (F.world w) h hl

theorem view (o : Observation) :
    o.Valid (F.states w) ↔
      (w.mother (F.site (F.walk o.path) o.k false) ↔ o.side = 0) := by
  simp [Observation.Valid,states,snapshot,inside]

end Fan
end Hepta.Petal
