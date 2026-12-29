module
public import Hepta.SignedRelation
public import Hepta.Mirror

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Finset

def signed (τ : Weight) (a : Placement) :=
  if a.rev then -dagger (τ a.u) else τ a.u

def grade (d : Rate) (a : Placement) := if a.rev then -d a.u else d a.u

variable {g : Fin 5 → Placement} {d : Rate} {τ : Weight} {L : Layout 7}

theorem signed_pulse (hp : ∀ y, Pulse (τ y)) (a : Placement) : Pulse (signed τ a) := by
  unfold signed
  split
  · exact (hp _).dag.neg
  · exact hp _

theorem signed_pow (a : Placement) {n : ℕ} (hn : Odd n) :
    signed (τ^n) a = signed τ a ^ n := by
  unfold signed
  split <;> simp [MonoidHom.pow_apply,hn.neg_pow]

theorem signed_at (d : Rate) (k) (a : Placement) :
    At (signed (wave d k) a) (grade d a) := by
  unfold signed grade
  split
  · exact (wave_at d k _).dag.neg
  · exact wave_at d k _

theorem signed_sum (g : Fin 5 → Placement) (τ : Weight) :
    ∑ i, signed τ (g i) = block g τ false - dagger (block g τ true) := by
  rw [split_sum g]
  unfold block
  rw [map_sum,sub_eq_add_neg,← sum_neg_distrib]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl fun i hi => by simp [signed,mem_part.mp hi]
  · exact sum_congr rfl fun i hi => by simp [signed,mem_part.mp hi]

theorem same_grades {r : ℚ} (h : ∀ i, grade d (g i) = r) : constantGrades g d := by
  intro i j e
  have he := (h i).trans (h j).symm
  unfold grade at he
  rw [e] at he
  split at he
  · exact neg_injective he
  · exact he

/-- Equal terms from a rotational partner cannot occur in a split zero sum. -/
theorem rotation_uniform (h : L.realizes g) {i j : Fin 5} (hne : i ≠ j)
    (hr : (g i).rev = (g j).rev) (hu : (g i).u ^ 7 = (g j).u ^ 7)
    (d : Rate) : constantGrades g d := by
  by_contra hn
  obtain ⟨k,hk⟩ := balance h hn
  let τ := (wave d k)^7
  have he : τ (g i).u = τ (g j).u := by
    simp only [τ,MonoidHom.pow_apply,← map_pow,hu]
  have hp (l) : Pulse (signed τ (g l)) :=
    signed_pulse (τ := τ) (fun y => (wave_pulse d k y).pow 7) _
  have hs : ∑ l, signed τ (g l) = 0 := (signed_sum g τ).trans (sub_eq_zero.mpr hk)
  have ha (l) : At (signed τ (g l)) (7 * grade d (g l)) := by
    rw [signed_pow _ (by decide : Odd 7)]
    simpa using powered_at (signed_at d k (g l)) 7
  have hf : signed τ (g i) = signed τ (g j) := by rw [signed,signed,hr,he]
  apply hn
  apply same_grades (r := grade d (g i))
  intro l
  have hh := no_twin (by decide) hp ha hs hne hf l
  linarith

variable {q : Fin 3 → Placement}
theorem triple (q) (τ) :
    ∑ i, signed τ (Mirror.pack q i) = ∑ i : Fin 3, signed τ (q i) := by
  rw [Mirror.pack_sum]
  simp [signed,Mirror.one,Mirror.flip]

theorem shared_grade (h : L.realizes (Mirror.pack q)) (hn : ¬constantGrades (Mirror.pack q) d) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ i, grade d (q i) = a := by
  obtain ⟨k,hk⟩ := balance h hn
  have he : ∑ i : Fin 3, signed ((wave d k)^7) (q i) = 0 := by
    rw [← triple,signed_sum,hk,sub_self]
  let f := fun i => signed ((wave d k)^7) (q i)
  have hp (i) : Pulse (f i) := signed_pulse (τ := (wave d k)^7)
    (fun y => (wave_pulse d k y).pow 7) _
  have ha (i) : At ((f i)^3) (3*(7 * grade d (q i))) := by
    unfold f
    rw [signed_pow _ (by decide : Odd 7)]
    simpa using powered_at (powered_at (signed_at d k (q i)) 7) 3
  have hz : f 0 + f 1 + f 2 = 0 := by simpa [Fin.sum_univ_succ,← add_assoc] using he
  obtain ⟨h₁,h₂⟩ := triangle_all (hp 0) (hp 1) (hp 2) hz
  have hh (i) : (f 0)^3 = (f i)^3 := by
    refine Fin.cases rfl (fun j => Fin.cases h₁ (fun l => ?_) j) i
    rw [Subsingleton.elim l (0 : Fin 1)]
    exact h₂
  have hsame (i) : grade d (q i) = grade d (q 0) := by
    have ht := (ha i).same (hh i ▸ ha 0) ((hp i).pow 3).ne
    linarith
  refine ⟨_,?_,hsame⟩
  intro h0
  apply hn
  apply same_grades (r := 0)
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [grade,Mirror.one]
  · simp [grade,Mirror.pack,Mirror.flip]
  · rw [Mirror.pack_more,hsame,h0]

end Hepta.Gr
