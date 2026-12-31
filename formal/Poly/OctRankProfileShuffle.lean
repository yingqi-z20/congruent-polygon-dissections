module

public import Poly.OctRankBasic

@[expose] public section

/-! Subsequence counts modulo two. When multiplying two counts the first
letters may use distinct positions in either order, or the same position if
the letters agree. Repeated terms of this quasi-shuffle retain multiplicity. -/

namespace Poly.HexStrip.Rows.Oct.ProfileProof

abbrev Word := List Dir

def row (a : Dir) (u : Word) (prev : Word → List Word) : Word → List Word
  | [] => [a :: u]
  | b :: v =>
    (prev (b :: v)).map (a :: ·) ++ (row a u prev v).map (b :: ·) ++
      (if a = b then (prev v).map (a :: ·) else [])

def shuffle : Word → Word → List Word
  | [] => fun v => [v]
  | a :: u => row a u (shuffle u)

private theorem shuffle_cons (a b : Dir) (u v : Word) :
    shuffle (a :: u) (b :: v) =
      (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·) ++
        (if a = b then (shuffle u v).map (a :: ·) else []) := by
  rfl

def total (f : Word → F) : List Word → F
  | [] => 0
  | p :: L => f p + total f L

private theorem total_append (f : Word → F) (L M : List Word) :
    total f (L ++ M) = total f L + total f M := by
  induction L <;> simp [total, *, add_assoc]

@[simp] theorem sub_nil (w : Word) : sub w [] = 1 := by cases w <;> rfl

private theorem total_empty (a : Dir) (L : List Word) :
    total (sub []) (L.map (a :: ·)) = 0 := by
  induction L <;> simp [total, sub, *]

private theorem total_cons (c a : Dir) (w : Word) (L : List Word) :
    total (sub (c :: w)) (L.map (a :: ·)) =
      total (sub w) (L.map (a :: ·)) + if c = a then total (sub w) L else 0 := by
  induction L with
  | nil => simp [total]
  | cons p L ih =>
    rw [List.map_cons, total, total, sub, ih]
    by_cases h : c = a <;> simp only [h, ite_true, ite_false, total] <;> ac_rfl

theorem product (w u v : Word) :
    sub w u * sub w v = total (sub w) (shuffle u v) := by
  induction w generalizing u v with
  | nil =>
    cases u with
    | nil => simp [shuffle, total]
    | cons a u =>
      cases v with
      | nil => simp [shuffle, row, total]
      | cons b v =>
        rw [shuffle_cons, total_append, total_append]
        split <;> simp [total, total_empty, sub]
  | cons c w ih =>
    cases u with
    | nil => simp [shuffle, total]
    | cons a u =>
      cases v with
      | nil => simp [shuffle, row, total]
      | cons b v =>
        have h := ih (a :: u) (b :: v)
        rw [shuffle_cons, total_append, total_append] at h ⊢
        rw [sub, sub, total_cons, total_cons]
        by_cases hab : a = b
        · subst b
          rw [ite_eq_left rfl] at h ⊢
          rw [total_cons, ← ih u (a :: v), ← ih (a :: u) v, ← ih u v]
          by_cases hca : c = a <;> simp only [hca, ite_true, ite_false] <;>
            rw [add_mul, mul_add, h] <;> ring
        · rw [ite_eq_right hab] at h ⊢
          rw [total] at h ⊢
          rw [← ih u (b :: v), ← ih (a :: u) v]
          by_cases hca : c = a
          · subst c
            simp only [hab, ite_false, ite_true]
            rw [add_mul, mul_add, h]
            ring
          · by_cases hcb : c = b <;> simp only [hca, hcb, Ne.symm hab, ite_true, ite_false] <;>
              rw [add_mul, mul_add, h] <;> ring

end Poly.HexStrip.Rows.Oct.ProfileProof
