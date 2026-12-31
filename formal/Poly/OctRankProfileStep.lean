module

public import Poly.OctRankProfileShuffle

@[expose] public section

/-! A single quasi-shuffle equation determines a new coefficient from
previous ones, provided its multiplicity is odd. The check on packed masks
is a linear identity because the first factor has degree at most two. -/

namespace Poly.HexStrip.Rows.Oct.ProfileProof

def Fits (w : Word) (a b : Bool) (θ : ℕ → F) (p : Word) : Prop :=
  sub w p = ev θ (normal a b p)

/-- Agreement except at the coefficient currently being solved for. -/
def Prior (f g : Word → F) (p : Word) : List Word → Prop
  | [] => True
  | q :: L => if q = p then Prior f g p L else f q = g q ∧ Prior f g p L

def oddHits (p : Word) : List Word → Bool
  | [] => false
  | q :: L => if q = p then !(oddHits p L) else oddHits p L

private theorem difference (f g : Word → F) (p : Word) (L : List Word)
    (h : Prior f g p L) :
    total f L + total g L = if oddHits p L then f p + g p else 0 := by
  induction L with
  | nil => simp [total, oddHits]
  | cons q L ih =>
    rw [total, total, add_add_add_comm]
    rw [Prior] at h
    rw [oddHits]
    by_cases hqp : q = p
    · subst q
      simp only [ite_true] at h ⊢
      rw [ih h]
      cases oddHits p L <;> simp [CharTwo.add_self_eq_zero]
    · rw [ite_eq_right hqp] at h ⊢
      rw [h.1, CharTwo.add_self_eq_zero, zero_add, ih h.2]

def masks (a b : Bool) : List Word → ℕ
  | [] => 0
  | p :: L => normal a b p ^^^ masks a b L

private theorem masks_eval (a b : Bool) (θ : ℕ → F) (L : List Word) :
    ev θ (masks a b L) = total (fun p => ev θ (normal a b p)) L := by
  induction L <;> simp [total, masks, ev_xor, *]

def test (u v : Word) (a b : Bool) : Bool :=
  (normal a b u ≤ 1) &&
    (masks a b (shuffle u v) == if normal a b u = 1 then normal a b v else 0)

theorem step {w u v : Word} (p : Word) {a b : Bool} {θ : ℕ → F}
    (hθ : θ 0 = 1) (hu : Fits w a b θ u) (hv : Fits w a b θ v)
    (ht : ∀ i j, test u v i j = true) (ho : oddHits p (shuffle u v) = true)
    (hp : Prior (sub w) (fun q => ev θ (normal a b q)) p (shuffle u v)) :
    Fits w a b θ p := by
  have hh := ht a b
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  have h := difference _ _ _ _ hp
  unfold Fits at hu hv ⊢
  rw [ho, ite_eq_left rfl, ← product, ← masks_eval, hu, hv, hh.2] at h
  have he : normal a b u = 0 ∨ normal a b u = 1 := by omega
  rcases he with he | he <;>
    simp [he, hθ, CharTwo.add_self_eq_zero] at h <;>
    exact (add_eq_zero_iff_eq_neg.mp h.symm).trans (CharTwo.neg_eq _)

end Poly.HexStrip.Rows.Oct.ProfileProof
