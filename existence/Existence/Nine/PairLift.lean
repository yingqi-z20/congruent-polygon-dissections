module

public import Existence.Nine.PairTiles

/-! Match one copy of Wt on each of three layers to Y0. All membership
and uniqueness statements are on the same general-position set D. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Pair
open Complex DihedralGroup Function Poly.Winding Rounding Set
open scoped Classical

theorem exactly_one {ι : Type} [Fintype ι] {p : ι → Prop}
    (h : (∑ i, if p i then (1:ℤ) else 0) = 1) : ∃! i, p i := by
  rw [Finset.sum_boole] at h
  have hc : (Finset.univ.filter p).card = 1 := by exact_mod_cast h
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    Finset.card_eq_one_iff_existsUnique.mp hc

theorem hit {ι : Type} [Fintype ι] {p : ι → Prop} {i : ι}
    (hi : p i) : 1 ≤ ∑ j, if p j then (1:ℤ) else 0 := by
  rw [Finset.sum_boole]
  have hc : 0 < (Finset.univ.filter p).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact_mod_cast (show 1 ≤ (Finset.univ.filter p).card from hc)

theorem T_D (z : ℂ) : T z ∈ D ↔ z ∈ D := by
  have h := Kset.add_mem Kset.one_mem U_mem
  rw [T,← rot_five,← gf_D (r 5) z]
  exact ⟨fun hx => by simpa using sub_D hx h,fun hx => add_D hx h⟩

theorem iterate_D (n : ℕ) (z : ℂ) : T^[n] z ∈ D ↔ z ∈ D := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',T_D,ih]

theorem seed_D (s : ZMod 3) (z : ℂ) : seed s z ∈ D ↔ z ∈ D := by
  have h : (if s = 0 then 0 else 1 : ℂ) ∈ Kset := by
    split
    · exact Kset.zero_mem
    · exact Kset.one_mem
  rw [seed,← gf_D (initRot s) z]
  exact ⟨fun hx => by simpa using sub_D hx h,fun hx => add_D hx h⟩

theorem back_D (j : ZMod 3 × Fin 9) {z : ℂ} (hz : z ∈ D) : back j z ∈ D :=
  (gf_D _ _).mpr (sub_D hz (Γ_mem (offset j).property))

theorem seed_inside {x : ℂ} (hx : x ∈ D) (hw : x ∈ Wt) (s : ZMod 3) :
    seed s x ∈ W2 ∧ seed s x ∉ T '' Wminus := by
  have h := split_large ((seed_D s x).mpr hx)
  have hc : 1 ≤ ∑ i : ZMod 3, ind (seed i '' Wt) (seed s x) :=
    hit (p := fun i => seed s x ∈ seed i '' Wt) (i := s) (mem_image_of_mem _ hw)
  unfold ind at h hc
  split_ifs at h <;> first | omega | exact ⟨by assumption,by assumption⟩

theorem seed_unique {y : ℂ} (hy : y ∈ D) (hl : y ∈ W2) (hb : y ∉ T '' Wminus) :
    ∃! s : ZMod 3, y ∈ seed s '' Wt := by
  have h := split_large hy
  simp only [ind, ite_eq_right hb, ite_eq_left hl,add_zero] at h
  exact exactly_one h

/-- Adjoining exceptional points imposes no restriction on the comparison
outside D. This permits use of the abstract first-exit argument on ℂ. -/
def large : Set ℂ := {x | x ∈ D → x ∈ W2}

theorem T_sub : T '' Wminus ⊆ large := by
  intro x hx hd
  have h := split_large hd
  have hn : 0 ≤ ∑ s : ZMod 3, ind (seed s '' Wt) x := by
    apply Finset.sum_nonneg
    intro i _
    unfold ind
    split <;> norm_num
  simp only [ind,ite_eq_left hx] at hn h
  split at h <;> first | assumption | omega

variable (split : ∀ x ∈ D, ind Wminus x + ind Y0 x = ind W2 x)

include split in
theorem hole_sub : Wminus ⊆ large := by
  intro x hx hd
  have h := split x hd
  simp only [ind,ite_eq_left hx] at h
  split_ifs at h <;> first | assumption | omega

include split in
theorem lands (j : ZMod 3 × Fin 9) {x : ℂ} (hx : x ∈ D) (hc : x ∈ cell j) :
    start j x ∈ Y0 := by
  have hd : start j x ∈ D := (iterate_D _ _).mpr ((seed_D _ _).mpr hx)
  have hL : start j x ∈ W2 := hc.2.ends (fun _ => (seed_inside hx hc.1 j.1).1) T_sub hd
  have h := split _ hd
  have hn : start j x ∉ Wminus := hc.2.2
  simp only [ind,ite_eq_right hn,ite_eq_left hL,zero_add] at h
  split at h <;> first | assumption | omega

theorem choose_cell (s : ZMod 3) {x : ℂ} (hx : x ∈ D) (hw : x ∈ Wt) :
    ∃! n : Fin 9, x ∈ cell (s,n) := by
  obtain ⟨n,h⟩ := exit_exists (by decide) T_period (seed_inside hx hw s).2
  exact ⟨n,⟨hw,h⟩,fun m hm => Fin.ext (hm.2.unique h)⟩

include split in
theorem choose_origin {y : ℂ} (hy : y ∈ D) (ht : y ∈ Y0) :
    ∃! j : ZMod 3 × Fin 9, back j y ∈ cell j := by
  have h := split _ hy
  have hL : y ∈ W2 ∧ y ∉ Wminus := by
    simp only [ind,ite_eq_left ht] at h
    split_ifs at h <;> first | omega | exact ⟨by assumption,by assumption⟩
  obtain ⟨z,hz,hb,n,he,hyz⟩ := origin_exists (by decide) T_period (hole_sub split)
    (y := y) (fun _ => hL.1) hL.2
  have hD : z ∈ D := (iterate_D n.val z).mp (hyz ▸ hy : T^[n.val] z ∈ D)
  obtain ⟨s,⟨x,hw,hxz⟩,hs⟩ := seed_unique hD (hz hD) hb
  refine ⟨(s,n),?_,?_⟩
  · have hxy : start (s,n) x = y := by rw [start]; exact hxz.symm ▸ hyz
    change back (s,n) y ∈ cell (s,n)
    rw [← hxy,back_start]
    exact ⟨hw,by change Exit T Wminus n.val (seed s x); rwa [hxz]⟩
  · intro j hj
    have hn := (seed_inside (back_D j hy) hj.1 j.1).2
    have e := origin_unique T_injective hn hb hj.2 he ((start_back j y).trans hyz.symm)
    exact Prod.ext (hs _ ⟨_,hj.1,e.1⟩) (Fin.ext e.2)

end Existence.Nine.Pair
