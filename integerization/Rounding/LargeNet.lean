module

public import Rounding.Integerize

/-! Corollary D.1 in the original integer convention. The greedy
procedure blocks distances ≤ M-1, so maximality gives distance < M. -/

@[expose] public section
noncomputable section
namespace Rounding.Atlas
open scoped Classical
open Cover
variable {V E : Type} {G : Graph V E} {d B C M : ℕ}
    {A : Atlas G d B} {t : Labels V E B C} {s : V → Option (Fin (J B d))}

def Candidate (A : Atlas G d B) (M : ℕ) (s : V → Option (Fin (J B d))) (e : E) (c : V) :=
  (∃ j, s c = some j) ∧ A.π c (G.src e) ∈ box 0 (2*B*M) ∧ A.π c (G.dst e) ∈ box 0 (2*B*M)

structure LargeNet (A : Atlas G d B) (t : Labels V E B C) (M : ℕ)
    (s : V → Option (Fin (J B d))) : Prop where
  net : ∀ x, ∃ c j, s c = some j ∧ A.ρ x c < M
  separated : ∀ c c' j k, s c = some j → s c' = some k → c ≠ c' → M ≤ A.ρ c c'
  covers : ∀ e, ∃ c, A.Candidate M s e c
  thickens : ∀ c x y, A.π c x ∈ box 0 (2*B*M) → A.ρ x y ≤ M → A.π c y ∈ box 0 (3*B*M)
  bounded : ∀ c x, A.π c x ∈ box 0 (3*B*M) → A.ρ c x ≤ (2*B+3*d*B^2)*M
  apart : ∀ c c' j, s c = some j → s c' = some j → c ≠ c' → ∀ x y,
    A.π c x ∈ box 0 (3*B*M) → A.π c' y ∈ box 0 (3*B*M) → 1 < A.ρ x y
  owner : ∀ e, ∃! c, A.Candidate M s e c ∧
    ∀ c', A.Candidate M s e c' → t.temp c ≤ t.temp c'

private theorem widen {x y : Grid d} {m n : ℕ} (h : y ∈ box x m) (hm : m ≤ n) :
    y ∈ box x n := mem_box.mpr fun i => (mem_box.mp h i).trans (Int.ofNat_le.mpr hm)

theorem core_thickens (A : Atlas G d B) (c x y : V)
    (hx : A.π c x ∈ box 0 (2*B*M)) (hy : A.ρ x y ≤ M) : A.π c y ∈ box 0 (3*B*M) := by
  apply mem_box.mpr
  intro i
  refine (abs_sub_le _ (A.π c x i) _).trans ?_
  refine (add_le_add (mem_box.mp (A.geom.upper c x y) i) (mem_box.mp hx i)).trans ?_
  rw [← Int.natCast_add]
  exact Int.ofNat_le.mpr (by nlinarith [Nat.mul_le_mul_left B hy])

theorem outer_bounded (A : Atlas G d B) (hd : 1 ≤ d) (hm : 1 ≤ M) (c x : V)
    (hx : A.π c x ∈ box 0 (3*B*M)) : A.ρ c x ≤ (2*B+3*d*B^2)*M := by
  apply (A.geom.lower c c x (3*B*M) (by rw [A.geom.origin]; exact hx)).trans
  nlinarith [Nat.mul_le_mul_right (3*B^2*M) hd,Nat.mul_le_mul_left B hm]

private theorem enlarged (hm : 4 ≤ M) {x : Grid d} (h : x ∈ box 0 (3*B*M)) :
    x ∈ box 0 (4*B*(M-1)) := by
  apply widen h
  rw [mul_right_comm 3 B M,mul_right_comm 4 B (M-1)]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A temporary colour already distinguishes all possible owners of an edge. -/
theorem candidate_inj (hm : 4 ≤ M) (ht : A.Proper t (M-1)) {e : E} {c c' : V}
    (hc : A.Candidate M s e c) (hc' : A.Candidate M s e c')
    (he : t.temp c = t.temp c') : c = c' := by
  have ha (x : V) (h : A.Candidate M s e x) :
      A.ρ x (G.src e) ≤ B*(4*B*(M-1)+1) :=
    A.geom.expanded (enlarged hm (widen h.2.1 (by gcongr; omega)))
  apply ht.paint _ _ _ he
  refine (A.geom.tri c (G.src e) c').trans ?_
  rw [A.geom.symm (G.src e)]
  apply (Nat.add_le_add (ha c hc) (ha c' hc')).trans
  unfold conflict
  have hb : B ≤ B^2*(M-1) :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) B).trans (Nat.le_mul_of_pos_right _ (by omega))
  nlinarith

theorem candidate_owner (hm : 4 ≤ M) (ht : A.Proper t (M-1)) {e : E}
    (hex : ∃ c, A.Candidate M s e c) :
    ∃! c, A.Candidate M s e c ∧ ∀ c', A.Candidate M s e c' → t.temp c ≤ t.temp c' := by
  have h : ∃ n : ℕ, ∃ c, A.Candidate M s e c ∧ (t.temp c).val = n :=
    hex.elim fun c hc => ⟨_,c,hc,rfl⟩
  obtain ⟨c,hc,he⟩ := Nat.find_spec h
  have hmin (c' : V) (hc' : A.Candidate M s e c') : t.temp c ≤ t.temp c' :=
    Fin.le_def.mpr (he.le.trans (Nat.find_min' h ⟨c',hc',rfl⟩))
  exact ⟨c,⟨hc,hmin⟩,fun c' hc' => candidate_inj hm ht hc'.1 hc
    (le_antisymm (hc'.2 c hc) (hmin c' hc'.1))⟩

theorem large_net (hd : 2 ≤ d) (hm : 4 ≤ M) (hB : B < M) (ht : A.Proper t (M-1)) :
    A.LargeNet t M (colour B d (M-1) A.ρ t.temp) := by
  have h := valid A.geom (by omega : B ≤ M-1) ht.paint
  have hex (e : E) : ∃ c, A.Candidate M (colour B d (M-1) A.ρ t.temp) e c := by
    obtain ⟨c,j,hc,h₁,h₂⟩ := h.core _ _ (A.hop e)
    exact ⟨c,⟨j,hc⟩,widen h₁ (Nat.mul_le_mul_left _ (Nat.sub_le ..)),
      widen h₂ (Nat.mul_le_mul_left _ (Nat.sub_le ..))⟩
  refine ⟨?_,?_,hex,A.core_thickens,A.outer_bounded (by omega) (by omega),?_,
    fun e => candidate_owner hm ht (hex e)⟩
  · intro x
    obtain ⟨c,j,hc,hx⟩ := h.cover x
    exact ⟨c,j,hc,by omega⟩
  · intro c c' j k hc hc' hne
    have := h.separated _ _ _ _ hc hc' hne
    omega
  · intro c c' j hc hc' hne x y hx hy
    exact h.apart _ _ _ hc hc' hne _ _ (enlarged hm hx) (enlarged hm hy)

end Rounding.Atlas
