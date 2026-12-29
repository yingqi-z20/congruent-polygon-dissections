module
public import Hepta.FineLocal

@[expose] public section
namespace Hepta.Fine
open Petal

def verify (a : Bits) (n : ℕ) : Script → Info → Bool
  | .stop,z => blocked n a z
  | .go e t,_ => decide (e.k<n) && verify a n t .empty
  | .see k j t,z => decide (k<n) && verify a n t (z.look k (decide (j=0)))
  | .infer e b sub t,z =>
      decide (e.k<n) && verify a n sub (Info.start e (!b)) && verify a n t (z.set n e b)

def accept (a : Bits) (n : ℕ) (t : Script) := verify a n t (Info.empty.look 0 true)

theorem reject {n : ℕ} {a : Bits} (ht : Valid n a)
    {s : Path → State} (hs : World n s) (t : Script) (p : Path)
    (ho : ∀ o ∈ t.needs p, o.Valid s) {z : Info} (hz : z.Holds n (s p))
    (h : verify a n t z) : False := by
  induction t generalizing p z with
  | stop => exact local_sound ht (hs.law _) hz h
  | go e t ih =>
    rw [verify,Bool.and_eq_true] at h
    exact ih _ ho (Info.initial _ _) h.2
  | see k j t ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Script.needs] at ho
    have he : (s p).p k = (decide (j=0)) := by
      exact ho _ (List.mem_cons_self ..)
    exact ih p (fun o h => ho o (List.mem_cons_of_mem _ h)) (hz.look h.1 he) h.2
  | infer e b sub t ih it =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Script.needs] at ho
    have hk := h.1.1
    have ha : (s p).word n e = b := by
      by_contra hc
      have hb : (s (p.next e)).back e = !b := by
        rw [hs.share p e hk]
        grind
      exact ih (p.next e) (fun o h => ho o (List.mem_append_left _ h)) (Info.back hs.pos hb) h.1.2
    exact it p (fun o h => ho o (List.mem_append_right _ h)) (hz.set hk ha) h.2

theorem sound {n : ℕ} {a : Bits} (ht : Valid n a) {s : Path → State} (hs : World n s)
    {t : Script} (h : accept a n t) (ho : ∀ o ∈ t.needs .origin, o.Valid s) : False :=
  reject ht hs _ _ ho ((Info.initial _ _).look hs.pos hs.root) h

end Hepta.Fine
