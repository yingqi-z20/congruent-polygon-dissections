module
public import Hepta.ShiftX42

/-! The exceptional (0,1,13) | (0,3) class cannot occur. -/

@[expose] public section
noncomputable section
namespace Hepta

namespace X42.Residue
variable {P : Frame 42} {s : Standard P} (u : Residue s) (p q : E)

def evaluation := Lat.evaluate (u.project p q) rt rt_zero rt_add

def mat := P.matrix.map (u.evaluation p q)

theorem rows (f : Deck 42 → K) (hf : (u.mat p q).mulVec f = 0) :
    Rows u.data p q (fun j z => f (s.view false j z)) (fun j z => f (s.view true j z)) := by
  have eqn (b j z) :
      ∑ i, u.wt p q b j z (s.e i) * f (P.move (s.e i) (s.view b j z)) = 0 := by
    have hh := congrFun hf (s.view b j z)
    rw [mat,P.matrix_apply] at hh
    rw [← Equiv.sum_comp s.e] at hh
    simpa only [evaluation,Lat.eval_mon,wt,Pi.zero_apply] using hh
  refine ⟨fun j => funext (fun z => congrArg f (s.view_six false j z)),
    fun j => funext (fun z => congrArg f (s.view_six true j z)),?_⟩
  intro j z
  constructor
  · have h := eqn false j z
    simp only [Fin.sum_univ_five,s.move0,s.move1,s.move2,s.move3,s.move4,wt0,wt1,
      one_mul,Bool.not_false] at h
    simpa only [plain,data] using h
  · have h := eqn true j z
    simp only [Fin.sum_univ_five,s.move0,s.back1,s.back2,s.move3,s.back4,wt0,wt1,
      one_mul,Bool.not_true] at h
    simpa only [back,data] using h

theorem seven (hg : good u.data p q) : nullity (u.mat p q) ≤ 7 :=
  upper _ s.view s.view_onto hg (u.rows p q)

theorem eight : 8 ≤ nullity (u.mat p q) := by
  have he : 4 * groups 42 = 8 := by unfold groups; decide
  exact he ▸ P.bound s.bound (u.evaluation p q)

theorem impossible (u : Residue s) : False := by
  obtain ⟨p,q,hg⟩ := choose u.nonzero
  exact (by decide : ¬ 8 ≤ 7) ((u.eight p q).trans (u.seven p q hg))

end X42.Residue

namespace Q42
variable {g : Fin 5 → Placement} {b : Bool} {L : Layout 7}
  {n : Names g b false} {D : Diagram g 42} {z : ℂ}

theorem Spelling.impossible_exception (s : Spelling n D z ⟨1,13,3⟩) (hg : L.realizes g) :
    False := by
  obtain ⟨P,⟨a⟩⟩ := X42.standard s hg
  obtain ⟨u⟩ := a.residue
  exact u.impossible

def remaining (f : Bool) := if f then catalog f else (catalog f).tail

theorem reduced (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z) (hp : L.Period 42) :
    ∃ b f, ∃ (n : Names g b f) (D : Diagram g 42), ∃ z w, w ∈ remaining f ∧ Spelling n D z w := by
  obtain ⟨b,f,n,D,z,w,hw,s⟩ := roster hg he hp
  refine ⟨b,f,n,D,z,w,?_,s⟩
  cases f
  · rcases List.mem_cons.mp hw with rfl|h
    · exact (s.impossible_exception hg).elim
    exact h
  exact hw

end Q42
end Hepta
