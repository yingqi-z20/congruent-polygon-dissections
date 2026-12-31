module

public import Poly.TriBandGeo
public import Poly.TriCover

@[expose] public section

/-! A tiled trapezoid of positive height divisible by the piece size
produces simultaneous tilings of both triangular boards. -/

namespace Poly.TriBoard
open Set Band

variable {m H b B K L : ℕ} {S : Set Point}

theorem Tiled.column (hd : 2*m+1 ∣ H) : Tiled m (Band.column H) := by
  have hp : Tiled m (Band.column (2*m+1)) := by
    rw [column_piece]
    exact Tiled.piece m (post m)
  obtain ⟨k,rfl⟩ := hd
  induction k with
  | zero =>
    rw [Nat.mul_zero, show Band.column 0 = ∅ by
      apply eq_empty_of_forall_notMem
      intro p hp
      simp only [Band.column, mem_ofPred_eq] at hp
      omega]
    exact Tiled.empty m
  | succ k ih =>
    obtain ⟨he,hdis⟩ := column_add ((2*m+1)*k) (2*m+1)
    rw [Nat.mul_succ, he]
    exact ih.union (hp.translate _) hdis

/-- Enlarge a trapezoid by adjoining whole columns on the left. -/
theorem Tiled.widen (ht : Tiled m (band H b)) (hd : 2*m+1 ∣ H) (hb : b ≤ B) :
    Tiled m (band H B) := by
  induction B, hb using Nat.le_induction with
  | base => exact ht
  | succ w _ ih =>
    obtain ⟨he,hdis⟩ := grow H w
    rw [he]
    exact (Tiled.column hd).union (ih.translate (1,0)) hdis

/-- Pile bands of successively smaller widths, keeping the right edge straight. -/
theorem Tiled.stack (ht : Tiled m (band H b)) (hd : 2*m+1 ∣ H) (hk : H ∣ K) (hb : b ≤ B) :
    Tiled m (band K B) := by
  obtain ⟨k,rfl⟩ := hk
  induction k with
  | zero =>
    rw [Nat.mul_zero, show band 0 B = ∅ by
      apply eq_empty_of_forall_notMem
      intro p hp
      simp only [band, mem_ofPred_eq] at hp
      omega]
    exact Tiled.empty m
  | succ k ih =>
    obtain ⟨he,hdis⟩ := Band.stack H (H*k) B
    rw [Nat.mul_succ, add_comm, he]
    exact (ht.widen hd (by omega)).union (ih.translate (0,H)) hdis

theorem Tiled.spin (ht : Tiled m S) (c : ℤ) : Tiled m (Band.spin c '' S) :=
  ht.affine _ (spin_inj c) (Equiv.refl _) (fun _ d => d+1) (spin_step c)

/-- Three cyclic copies of a band cover a board. -/
theorem Tiled.board (hL : 0 < L) (e : Bool) (ht : Tiled m (band L (width L e))) :
    Tiled m (TriBoard.board (3*L) e) := by
  have hs : Tiled m (sector L (sideSum L e)) := by
    rw [sector_eq hL e]
    exact ht.translate _
  obtain ⟨he,hst,hu⟩ := sector_partition L e
  rw [he]
  have ht' := hs.spin (sideSum L e)
  exact (hs.union ht' hst).union (ht'.spin _) hu

theorem boards_of_band {m H b : ℕ} (hH : 0 < H) (hd : 2*m+1 ∣ H)
    (ht : Tiled m (band H b)) :
    ∃ N : ℕ, 0 < N ∧ (2*m+1 ∣ N) ∧ ∀ e, Tiled m (board N e) := by
  let L := H*(b+1)
  have hl : b < L := by
    have := Nat.mul_le_mul_right (b+1) (show 1 ≤ H from hH)
    rw [Nat.one_mul] at this
    exact this
  have hL : 0 < L := by omega
  have hdL : H ∣ L := Nat.dvd_mul_right H _
  refine ⟨3*L, by omega, dvd_mul_of_dvd_right (hd.trans hdL) _, fun e => ?_⟩
  apply Tiled.board hL
  exact ht.stack hd hdL (by unfold width; split <;> omega)

end Poly.TriBoard
