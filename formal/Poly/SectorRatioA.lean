module

public import Poly.SectorEncode

@[expose] public section

/-! The additional constraint for family A can be obtained from
a single dihedral orbit. All terminal actions together account
for a strictly positive integer coefficient in that orbit count. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical
variable {d k : ℕ} {T : Template} {A : Fin k → Move} {lo hi : ℝ} {s o : Bool}
    {U : State} {S : Table} {w u : ℝ}

def undo (s : Bool) (lo hi x : ℝ) := if s then hi-x else x+lo

theorem shift_sum (hd : 2 ≤ d) (ht : Tiles d T A) (lo hi : ℝ) (s o : Bool)
    (c : ℝ → ℕ) :
    (∑ j ∈ Finset.range d, ∑ a ∈ (table d A lo hi s o).state d j, c (undo s lo hi a.2.1)) =
    ∑ i, c (A i).shift := by
  have e (i) : undo s lo hi (normRay lo hi s o (A i)).1 = (A i).shift := by
    cases s <;> simp [undo,normRay]
  simp only [state_sum,ray_sum hd ht,e,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let t := normTurn d s (A i)
  rw [Finset.sum_eq_single_of_mem (t % d) (Finset.mem_range.mpr
    (Nat.mod_lt _ (by omega : 0 < d)))]
  · rcases split_mod hd (Nat.mod_modEq t d).symm with h|h
    · rw [ite_eq_left h,ite_eq_right (mod_ne_add hd h),add_zero]
    · have h' : ¬ t ≡ t % d [MOD 2*d] := fun h' => mod_ne_add hd h' h
      rw [ite_eq_right h',ite_eq_left h,zero_add]
  · intro j hj hn
    have h : ¬ t ≡ j [MOD d] := fun he => hn
      ((he.symm.trans (Nat.mod_modEq ..).symm).eq_of_lt_of_lt
        (Finset.mem_range.mp hj) (Nat.mod_lt _ (by omega)))
    have h₀ : ¬ t ≡ j [MOD 2*d] := fun he => h (he.of_mul_left 2)
    have h₁ : ¬ t ≡ j+d [MOD 2*d] :=
      fun he => h (Nat.modEq_add_modulus_iff.mp (he.of_mul_left 2))
    rw [ite_eq_right h₀,ite_eq_right h₁,add_zero]

private theorem a_moves (hU : U ∈ states .A) :
    U.map (fun a => a.2.1) = [0,0] ++ List.replicate (U.length-2) 1 ∧ 2 ≤ U.length := by
  have h : (states .A).all (fun V =>
      decide (V.map (fun a => a.2.1) = [0,0] ++ List.replicate (V.length-2) 1 ∧
        2 ≤ V.length)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h U hU)

theorem sum_codeA (h : Scale .A w u) (hU : U ∈ states .A) (c : ℝ → ℕ) :
    (∑ a ∈ decode .A w u U, c a.2.1) =
      2*c 0 + (U.length-2)*c w := by
  have he : coord .A w u 1 = w := h.top
  rw [decode,List.sum_toFinset _ (h.nodup hU)]
  change ((U.map (inflate .A w u)).map (fun a => c a.2.1)).sum = _
  have hh : (U.map (inflate .A w u)).map (fun a => c a.2.1) =
      (U.map (fun a => a.2.1)).map (fun i => c (coord .A w u i)) := by
    rw [List.map_map,List.map_map]
    rfl
  rw [hh,(a_moves hU).1,List.map_append,List.sum_append,List.map_replicate]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,coord_zero,he,add_zero,
    List.sum_replicate,smul_eq_mul,two_mul]

theorem classA_sum (hd : 2 ≤ d) (ht : Tiles d T A)
    (h : Pattern (table d A lo hi s o) d .A u) :
    ∃ m : ℕ, ∀ c : ℝ → ℕ, (∑ i, c (A i).shift) =
      2*d*c (undo s lo hi 0) + m*c (undo s lo hi (hi-lo)) := by
  choose V hv he using h.2
  refine ⟨∑ j ∈ Finset.range d, ((V j).length-2),fun c => ?_⟩
  rw [← shift_sum hd ht lo hi s o c]
  have hh (j) : (∑ a ∈ (table d A lo hi s o).state d j, c (undo s lo hi a.2.1)) =
      2*c (undo s lo hi 0) + ((V j).length-2)*c (undo s lo hi (hi-lo)) := by
    rw [he]
    exact sum_codeA h.1 (hv j) (fun x => c (undo s lo hi x))
  simp_rw [hh,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
    ← Finset.sum_mul]
  ring

theorem extraA (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (i j : Fin k) (hk : 2*d < k) (h : Pattern (table d A (A i).shift (A j).shift s o) d .A u) :
    Extra .A (k / (2*(d:ℝ))) := by
  intro _
  let lo := (A i).shift
  let hi := (A j).shift
  let y := if s then i else j
  have hy : undo s lo hi (hi-lo) = (A y).shift := by cases s <;> simp [undo,y,lo,hi]
  obtain ⟨c,hc,hb,hc'⟩ := orbit_count_bounded hd hl ht y
  obtain ⟨m,hm⟩ := classA_sum hd ht h
  have h₁ := hm (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h₁
  let a := c (undo s lo hi 0)
  let b := c (A y).shift
  have hh : 2*d*a + m*b = 2*(2*d) := by
    rw [hm,hy] at hc'
    exact hc'
  have hp : 0 < m*b := Nat.mul_pos (by omega) hc
  have ha : a ≤ 1 := by
    by_contra! h'
    have := Nat.mul_le_mul_left (2*d) (show 2 ≤ a by omega)
    omega
  refine ⟨a,b,ha,hc,hb _,?_⟩
  have he : 2*(d:ℝ)*a + m*b = 2*(2*(d:ℝ)) := by exact_mod_cast hh
  have h₂ : (k:ℝ) = 2*d + m := by exact_mod_cast h₁
  have h₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [h₂]
  field_simp
  linarith

end Poly.Lift.Restrict
