module
public import Hepta.Diagram

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Function Finset Matrix

variable {g : Fin 5 → Placement} {m : ℕ} [NeZero m] (D : Diagram g m) {L : Layout 7}

def rhs (u : Circle) (w : ℂ) :=
  (X (u * w) - X u) • D.posMark u + (X (-(u * w)) - X (-u)) • D.negMark u

def rotated (L : Layout 7) (u : Circle) (j : ℕ) (v : Deck m) :=
  turnMass u (L.boundary j (translateView u (D.col v)))

theorem step (hg : L.realizes g) (u : Circle) (j : ℕ) :
    D.matrix *ᵥ D.rotated L u j = D.rhs u (root 7^(j+1)) - D.rhs u (root 7^j) := by
  ext v : 1
  rw [apply_matrix]
  have he := congrArg (turnMass u) (L.equation hg j (translateView u (D.row v)))
  simp only [act,map_sum,map_add,map_mul,edge,opp,map_sub,turnMass_X,
    Placement.translate_vec,Placement.translate_perm,← match_perm] at he
  have hz (x : ℂ) : turnMass u (hit 7 x 0) = hit 7 x 0 := by
    unfold hit
    split <;> simp
  rw [hz,hz,mul_neg,mul_neg] at he
  refine he.trans ?_
  simp only [rhs,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,posMark,
    negMark,translateView,Cycle.plus,Circle.coe_neg]
  ring

theorem endpoints (hg : L.realizes g) (u : Circle) (j : ℕ) :
    ∃ v, D.matrix *ᵥ v = D.rhs u (root 7 ^ j) := by
  induction j with
  | zero => exact ⟨0,by simp [rhs]⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨D.rotated L u j + v,by rw [mulVec_add,step D hg,hv,sub_add_cancel]⟩

theorem counts (hg : L.realizes g) (h7 : 7 ∣ m) (neg : Bool)
    (hn : neg = false → Odd m ∧ D.axis ^ m ≠ -1) :
    Counts neg D.matrix (groups m) := by
  let h := NeZero.pos m
  let y := fun a : Fin (groups m) => Cycle.basic h a.val
  have ha := endpoint_bound neg D.matrix
    (fun a => D.posMark (y a).val) (fun a => D.negMark (y a).val)
    (fun a i => (root m)^a.val * root 7 ^ (i.val+1))
    (fun a => root m^a.val) D.columns (fun a => D.marks h7 (y a))
    (direction_basis h) (fun he a => D.no_negative h7 (hn he).1 (hn he).2 (y a))
    (fun a i => D.endpoints hg (y a).val (i.val+1))
  rwa [Fintype.card_fin] at ha

end Hepta.Diagram
