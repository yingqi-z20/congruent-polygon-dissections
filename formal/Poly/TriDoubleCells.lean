module

public import Poly.TriDoubleCopies

@[expose] public section

/-! A common triangular macro partition for both integer boards. The
offset is zero for the first board and one for the second. -/
namespace Poly.TriBoard.Double
open Set
variable {L : ℕ} {b : Bool}

def eps (b : Bool) : ℤ := if b then 1 else 0

theorem eps_bounds (b : Bool) : 0 ≤ eps b ∧ eps b ≤ 1 := by
  cases b <;> simp [eps]

def localTile (L : ℕ) (b v : Bool) : Set Point :=
  {z | 0 ≤ z.1 ∧ z.1 < L ∧ 0 ≤ z.2 ∧ z.2 < L ∧
    if v then L ≤ z.1 + z.2 + eps b else z.1 + z.2 + eps b < L}

def tile (L : ℕ) (b : Bool) (z : Point × Bool) : Set Point :=
  shifted (L • z.1) (localTile L b z.2)

theorem board_iff (N : ℕ) (b : Bool) (p : Point) :
    p ∈ board N b ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2+eps b < N := by
  cases b <;> simp [board,eps]
  omega

theorem tile_up (L : ℕ) (b : Bool) (p : Point) :
    tile L b (p,false) = shifted (L • p) (board L b) := by
  have h : localTile L b false = board L b := by
    ext z
    rw [board_iff]
    simp only [localTile,mem_ofPred_eq,Bool.false_eq_true,ite_false]
    have := eps_bounds b
    omega
  exact congrArg (shifted (L • p)) h

theorem tile_mem_iff (L : ℕ) (b v : Bool) (p z : Point) :
    z ∈ tile L b (p,v) ↔
      0 ≤ z.1 - L*p.1 ∧ z.1 - L*p.1 < L ∧
      0 ≤ z.2 - L*p.2 ∧ z.2 - L*p.2 < L ∧
      if v then L ≤ z.1 - L*p.1 + (z.2 - L*p.2) + eps b
           else z.1 - L*p.1 + (z.2 - L*p.2) + eps b < L := by
  simp only [tile,mem_shifted,localTile,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd]
  simp only [nsmul_eq_mul]

private theorem line_unique {x i j : ℤ} (hL : 0 < L)
    (hi : 0 ≤ x - L*i) (hi' : x - L*i < L)
    (hj : 0 ≤ x - L*j) (hj' : x - L*j < L) : i = j := by
  have h : (0:ℤ) < L := by omega
  rcases lt_trichotomy i j with he|he|he
  · linarith [mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) h.le]
  · exact he
  · linarith [mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) h.le]

theorem tile_unique (hL : 0 < L) {x y : Point × Bool} {z : Point}
    (hx : z ∈ tile L b x) (hy : z ∈ tile L b y) : x = y := by
  rcases x with ⟨p,v⟩
  rcases y with ⟨q,w⟩
  rw [tile_mem_iff] at hx hy
  obtain ⟨hx,hx',hu,hu',hv⟩ := hx
  obtain ⟨hy,hy',hs,hs',hw⟩ := hy
  have he : p = q := Prod.ext (line_unique hL hx hx' hy hy') (line_unique hL hu hu' hs hs')
  subst q
  cases v <;> cases w <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hv hw <;>
    first | rfl | omega

theorem tile_sub (hL : 0 < L) {z : Point × Bool} (hz : z.1 ∈ board 48 z.2) :
    tile L b z ⊆ board (48*L) b := by
  rcases z with ⟨p,v⟩
  change p ∈ board 48 v at hz
  obtain ⟨hi,hj,hij⟩ := (board_iff 48 v p).mp hz
  intro x hx
  obtain ⟨hx,hx',hy,hy',hv⟩ := (tile_mem_iff ..).mp hx
  have h : (0:ℤ) < L := by omega
  rw [board_iff,Nat.cast_mul]
  refine ⟨by linarith [mul_nonneg h.le hi],by linarith [mul_nonneg h.le hj],?_⟩
  have he := eps_bounds b
  cases v <;> norm_num [eps] at hij hv ⊢
  · linarith [mul_le_mul_of_nonneg_left (show p.1+p.2 ≤ 47 by omega) h.le]
  · have hh : eps b ≤ 1 := he.2
    unfold eps at hh
    linarith [mul_le_mul_of_nonneg_left (show p.1+p.2 ≤ 46 by omega) h.le,
      show x.1 - L*p.1 ≤ L-1 by omega,show x.2 - L*p.2 ≤ L-1 by omega]

theorem in_tile (hL : 0 < L) {x : Point} (hx : x ∈ board (48*L) b) :
    ∃ p v, p ∈ board 48 v ∧ x ∈ tile L b (p,v) := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := (board_iff ..).mp hx
  norm_num [Nat.cast_mul] at hx₃
  have h : (0:ℤ) < L := by omega
  let p : Point := (x.1/L,x.2/L)
  have hi : 0 ≤ p.1 := Int.ediv_nonneg hx₁ h.le
  have hj : 0 ≤ p.2 := Int.ediv_nonneg hx₂ h.le
  have hr (z : ℤ) : 0 ≤ z - L*(z/L) ∧ z - L*(z/L) < L := by
    rw [show z - L*(z/L) = z%L by linarith [Int.emod_add_mul_ediv z L]]
    exact ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩
  have hr₁ : 0 ≤ x.1 - L*p.1 ∧ x.1 - L*p.1 < L := hr x.1
  have hr₂ : 0 ≤ x.2 - L*p.2 ∧ x.2 - L*p.2 < L := hr x.2
  have hb := eps_bounds b
  by_cases ht : x.1 - L*p.1 + (x.2 - L*p.2) + eps b < L
  · refine ⟨p,false,(board_iff ..).mpr ⟨hi,hj,?_⟩,(tile_mem_iff ..).mpr
      ⟨hr₁.1,hr₁.2,hr₂.1,hr₂.2,ht⟩⟩
    by_contra! he
    norm_num [eps] at he
    linarith [mul_le_mul_of_nonneg_left he h.le]
  · refine ⟨p,true,(board_iff ..).mpr ⟨hi,hj,?_⟩,(tile_mem_iff ..).mpr
      ⟨hr₁.1,hr₁.2,hr₂.1,hr₂.2,le_of_not_gt ht⟩⟩
    by_contra! he
    norm_num [eps] at he
    linarith [mul_le_mul_of_nonneg_left he h.le]

end Poly.TriBoard.Double
