module

public import Poly.HexGridBoard
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Construct the shell of radius `n + 3` from three corner pieces and
two arms of length `n`, and their two cyclic images. The row argument
covers every outward shell cell. Exact multiplicity is then a count. -/

namespace Poly.HexGrid

def permute (m : Pose) : Pose :=
  ⟨![6,7,10,11,2,3,8,9,0,1,4,5] m.code, m.b, -m.a-m.b⟩

theorem permute_act (m : Pose) (p : Site) :
    act (permute m) p = rot 1 (act m p) := by
  rcases m with ⟨c,a,b⟩
  fin_cases c <;> apply Prod.ext <;> simp [permute, lin, act, rot] <;> omega

def rotPose (r : Fin 3) (m : Pose) : Pose := ![m, permute m, permute (permute m)] r

theorem rotPose_act (r : Fin 3) (m : Pose) (p : Site) :
    act (rotPose r m) p = rot r (act m p) := by
  fin_cases r <;> simp [rotPose, permute_act, rot, Prod.ext_iff]
  omega

theorem rot_add (r t : Fin 3) (p : Site) : rot (r+t) p = rot r (rot t p) := by
  fin_cases r <;> fin_cases t <;> apply Prod.ext <;> norm_num [rot] <;> omega

def anchor (n : ℕ) : Fin 3 → Pose :=
  ![⟨9, -(n : ℤ)-3, 1⟩, ⟨3, n+3, -2⟩, ⟨3, n+2, -1⟩]

def arm (n : ℕ) (b : Bool) (j : ℤ) : Pose :=
  if b then ⟨7, n+2, j-n-2⟩ else ⟨5, -(n : ℤ)-1, j+2⟩

abbrev Shell (n : ℕ) := Fin 3 × (Fin 3 ⊕ Bool × Fin n)

def shell (n : ℕ) (i : Shell n) : Pose :=
  rotPose i.1 (i.2.elim (anchor n) (fun a => arm n a.1 a.2.val))

theorem shell_size (n : ℕ) : Fintype.card (Shell n) = 6*n + 9 := by
  simp [Shell]
  ring

def Hit (n : ℕ) (p : Site) : Prop := ∃ i j, act (shell n i) (prot j) = p

theorem Hit.rotate {n : ℕ} {p : Site} (h : Hit n p) (r : Fin 3) : Hit n (rot r p) := by
  obtain ⟨⟨t,k⟩,j,rfl⟩ := h
  exact ⟨(r+t,k), j, by simp only [shell, rotPose_act, rot_add]⟩

private theorem hitAnchor {n : ℕ} {p : Site} (r k : Fin 3) (j : Fin 6)
    (h : rot r (act (anchor n k) (prot j)) = p) : Hit n p :=
  ⟨(r,.inl k), j, (rotPose_act ..).trans h⟩

private theorem hitArm {n : ℕ} {p : Site} (b : Bool) (t : ℤ) (j : Fin 6)
    (h₁ : 0 ≤ t) (h₂ : t < n) (h : act (arm n b t) (prot j) = p) : Hit n p := by
  refine ⟨(0,.inr (b,⟨t.toNat, by omega⟩)), j, ?_⟩
  simp [shell, rotPose, Int.toNat_of_nonneg h₁, h]

/-- For each sign the six possible outer radii differ from `3n` by
1, 2, 4, 5, 7, or 8. The index on the row is `u / 3`. A moving arm covers
`n` consecutive entries and the corner pieces cover the ends. -/
theorem shell_sector {n : ℕ} (b : Bool) {u v : ℤ}
    (h : admissible (n+3) u v) (hl : 3 * (n : ℤ) ≤ u+v) : Hit n (sector b u v) := by
  unfold admissible at h
  have hd : u+v = 3*(n:ℤ)+1 ∨ u+v = 3*(n:ℤ)+2 ∨ u+v = 3*(n:ℤ)+4 ∨
      u+v = 3*(n:ℤ)+5 ∨ u+v = 3*(n:ℤ)+7 ∨ u+v = 3*(n:ℤ)+8 := by omega
  cases b
  · rcases hd with h₁|h₂|h₄|h₅|h₇|h₈
    · apply hitArm false (u/3) 5 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = 0
      · apply hitAnchor 0 0 4
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      · apply hitArm false (u/3-1) 2 <;> try omega
        apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = 0
      · apply hitAnchor 0 0 1
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      · apply hitArm false (u/3-1) 0 <;> try omega
        apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = 0
      · apply hitAnchor 0 0 3
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h1 : u/3 = (n:ℤ)+1
      · apply hitAnchor 2 2 3
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm false (u/3-1) 3 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = 0
      · apply hitAnchor 0 0 0
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h1 : u/3 = (n:ℤ)+1
      · apply hitAnchor 2 2 1
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm false (u/3-1) 1 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = 0
      · apply hitAnchor 0 0 2
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h1 : u/3 = (n:ℤ)+1
      · apply hitAnchor 2 2 4
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h2 : u/3 = (n:ℤ)+2
      · apply hitAnchor 2 1 4
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm false (u/3-1) 4 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
  · rcases hd with h₁|h₂|h₄|h₅|h₇|h₈
    · apply hitArm true (u/3) 4 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = (n:ℤ)
      · apply hitAnchor 0 2 5
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm true (u/3) 1 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = (n:ℤ)
      · apply hitAnchor 0 2 2
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm true (u/3) 3 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = (n:ℤ)
      · apply hitAnchor 0 1 5
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h1 : u/3 = (n:ℤ)+1
      · apply hitAnchor 0 2 0
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm true (u/3) 0 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = (n:ℤ)
      · apply hitAnchor 0 1 2
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h1 : u/3 = (n:ℤ)+1
      · apply hitAnchor 0 1 3
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm true (u/3) 2 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega
    · by_cases h0 : u/3 = 0
      · apply hitAnchor 2 0 5
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h1 : u/3 = (n:ℤ)+1
      · apply hitAnchor 0 1 0
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      by_cases h2 : u/3 = (n:ℤ)+2
      · apply hitAnchor 0 1 1
        apply Prod.ext <;> simp [rot, act, lin, anchor, prot, sector] <;> omega
      apply hitArm true (u/3-1) 5 <;> try omega
      apply Prod.ext <;> simp [act, lin, arm, prot, sector] <;> omega

theorem shell_covers {n : ℕ} {p : Site} (hp : board (n+3) p) (hn : ¬ board n p) :
    Hit n p := by
  obtain ⟨r,b,u,v,ha,rfl⟩ := board_decomp hp
  apply Hit.rotate _ r
  apply shell_sector b ha
  obtain ⟨hu,hv,hm,he,_⟩ := ha
  exact le_of_not_gt (mt (board_sector r b hu hv hm he).mpr hn)

end Poly.HexGrid
