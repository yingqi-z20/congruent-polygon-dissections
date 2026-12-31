module

public import Rounding.GenerateDomain

@[expose] public section

/-! Explicit distance and volume estimates for balls in the undirected graph. -/

noncomputable section
namespace Rounding.Generate
open scoped Classical

variable {Γ : AddSubgroup ℂ} {d Q B n m : ℕ} {P : Γ →+ Grid d}
    {R : ℝ} {D : Finset Γ} {V E : Type} {G : Graph V E}
    {Δ : Set Γ}


theorem distance (C : Charts G d B) (c x y : V) :
    C.π c y ∈ box (C.π c x) (B*C.dist x y) ∧
    C.dist x y ≤ 2*B + B*(∑ i, (C.π c y i - C.π c x i).natAbs) := by
  refine ⟨C.atlas.geom.upper c x y,?_⟩
  let f (i : Fin d) := (C.π c y i - C.π c x i).natAbs
  have h : C.π c y ∈ box (C.π c x) (∑ i, f i) := by
    apply mem_box.mpr
    intro i
    have hi : f i ≤ ∑ j, f j :=
      Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa only [f,Int.natCast_natAbs] using Int.ofNat_le.mpr hi
  refine (C.dist_le (C.link_of_box c x y _ h)).trans ?_
  change B*((∑ i, f i) + 1) ≤ 2*B + B*(∑ i, f i)
  rw [Nat.mul_succ]
  omega

section
variable (C : Charts G d B)
include C

theorem ball_upper (x : V) (r : ℕ) (s : Finset V) (hs : ∀ y ∈ s, G.Link x y r) :
    s.card ≤ (2*(B*r)+1)^d * B := by
  have hsub : s ⊆ (box (0 : Grid d) (B*r)).biUnion (C.fiber x) := by
    intro y hy
    have hc := (hs y hy).grid_bound (C.π x) (C.span x)
    rw [C.origin] at hc
    exact Finset.mem_biUnion.mpr ⟨_,hc,(C.mem_fiber ..).mpr rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simpa only [card_box,smul_eq_mul] using
    (box (0 : Grid d) (B*r)).sum_le_card_nsmul
      (fun z => (C.fiber x z).card) B (fun z _ => C.fiber_card x z)

theorem ball_lower (x : V) (r : ℕ) (s : Finset V) (hs : ∀ y, G.Link x y r → y ∈ s)
    (k : ℕ) (hk : B*(k+1) ≤ r) : (2*k+1)^d ≤ s.card := by
  rw [← card_box (0 : Grid d) k]
  apply Finset.card_le_card_of_surjOn (C.π x)
  intro z hz
  obtain ⟨y,rfl⟩ := C.onto x z
  exact ⟨y,hs y ((C.link_of_box x x y k (by rw [C.origin]; exact hz)).mono hk),rfl⟩

/-- This holds for every finite presentation of the graph ball, including
the recursive enumeration from the actual incident stars. -/
theorem volume (x : V) (r : ℕ) (hr : 1 ≤ r)
    (s : Finset V) (hs : ∀ y, y ∈ s ↔ G.Link x y r) :
    r^d ≤ (2*B)^d * s.card ∧ s.card ≤ (2*B+1)^d * B * r^d := by
  constructor
  · by_cases h : B ≤ r
    · have hb : 0 < B := C.pos
      have hk : 1 ≤ r/B := Nat.div_pos h hb
      have h₁ := ball_lower C x r s (fun y => (hs y).mpr)
        (r/B - 1) (by rw [Nat.sub_add_cancel hk]; exact Nat.mul_div_le _ _)
      have h₂ : r ≤ 2*B*(r/B) := calc
        _ ≤ B*(r/B+1) := (Nat.lt_mul_div_succ r hb).le
        _ ≤ B*(2*(r/B)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
      have h₃ := Nat.pow_le_pow_left h₂ d
      rw [mul_pow] at h₃
      exact h₃.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : r/B ≤ 2*(r/B-1)+1) d).trans h₁))
    · have hs' : 1 ≤ s.card := Finset.card_pos.mpr ⟨x,(hs x).mpr (.refl G x r)⟩
      exact (Nat.pow_le_pow_left (by omega : r ≤ 2*B) d).trans (Nat.le_mul_of_pos_right _ hs')
  · have hw := ball_upper C x r s (fun y => (hs y).mp)
    have hc : 2*(B*r)+1 ≤ (2*B+1)*r := by rw [add_mul,one_mul,mul_assoc]; omega
    refine hw.trans ((Nat.mul_le_mul_right B (Nat.pow_le_pow_left hc d)).trans_eq ?_)
    rw [mul_pow, Nat.mul_right_comm]

theorem component_volume {cost : Γ → ℕ} (S : Lattice.Component G P Q R D cost)
    (x : V) (r : ℕ) (hr : 1 ≤ r) :
    r^d ≤ (2*B)^d * (S.ball x r).card ∧
      (S.ball x r).card ≤ (2*B+1)^d * B * r^d :=
  volume C x r hr _ (S.mem_ball x · r)

/-- An exact graph ball at a real radius, enumerated in a finite chart. -/
def realBall (x : V) (r : ℝ) : Finset V :=
  (C.atlas.verts x (B * ⌊r⌋₊)).filter (fun y => (C.dist x y : ℝ) ≤ r)

theorem mem_realBall (x y : V) (r : ℝ) :
    y ∈ realBall C x r ↔ (C.dist x y : ℝ) ≤ r := by
  rw [realBall,Finset.mem_filter,Atlas.mem_verts]
  refine and_iff_right_of_imp ?_
  intro h
  have hb := C.atlas.geom.upper x x y
  rw [C.atlas.geom.origin,mem_box] at hb
  exact mem_box.mpr fun i => (hb i).trans
    (Int.ofNat_le.mpr (Nat.mul_le_mul_left B (Nat.le_floor h)))

end

/-- The two constants are fixed before specifying the graph or its root.
They apply to every real radius at least one. -/
theorem polynomial (B d : ℕ) (hb : 1 ≤ B) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
    ∀ {V E : Type} {G : Graph V E} (C : Charts G d B) (x : V) (r : ℝ), 1 ≤ r →
      c*r^d ≤ ((realBall C x r).card : ℝ) ∧ ((realBall C x r).card : ℝ) ≤ M*r^d := by
  have hp : 0 < B := hb
  refine ⟨((4*(B:ℝ))^d)⁻¹,(2*(B:ℝ)+1)^d*B,by positivity,by positivity,?_⟩
  intro V E G C x r hr
  let s := realBall C x r
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hk : 1 ≤ ⌊r⌋₊ := Nat.floor_pos.mpr hr
  have hs (y : V) : y ∈ s ↔ G.Link x y ⌊r⌋₊ := by
    rw [show s = realBall C x r from rfl,mem_realBall,← Nat.le_floor_iff hr',← C.le_iff_link]
    rfl
  obtain ⟨hl,hu⟩ := volume C x _ hk s hs
  have hk' : (1:ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hk
  have hd : r ≤ 2*(⌊r⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one r]
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    calc
      r^d ≤ (2*(⌊r⌋₊:ℝ))^d := pow_le_pow_left₀ hr' hd d
      _ = 2^d * (⌊r⌋₊:ℝ)^d := by rw [mul_pow]
      _ ≤ 2^d * ((2*(B:ℝ))^d * (s.card:ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
      _ = (4*(B:ℝ))^d * (s.card:ℝ) := by rw [← mul_assoc,← mul_pow]; ring
  · calc
      (s.card : ℝ) ≤ (2*(B:ℝ)+1)^d*B*(⌊r⌋₊:ℝ)^d := by exact_mod_cast hu
      _ ≤ (2*(B:ℝ)+1)^d*B*r^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le hr') d)
          (by positivity)

end Rounding.Generate
