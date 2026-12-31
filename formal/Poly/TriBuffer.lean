module

public import Mathlib.Data.List.Indexes
public import Poly.TriWords

@[expose] public section

/-! Realization of the auxiliary group moves with finitely many extra rows,
and removal of those rows by reflecting one finite derivation. -/

namespace Poly.TriWords
variable {m : ℕ} {u v w x : Word}

def pad (m a : ℕ) : Word := run 0 ((2*m+1)*a)
def ramp (m a : ℕ) : Word := desc 0 ((2*m+1)*a)

/-- Only the source and target may borrow different numbers of complete
blocks of zero rows. The witness itself is length-preserving. -/
def Stable (m : ℕ) (u v : Word) : Prop :=
  ∃ a b, Flow m (u ++ pad m a) (v ++ pad m b)

theorem Flow.length (h : Flow m u v) : u.length = v.length := by
  induction h with
  | refl _ => rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | append _ _ h₁ h₂ => simp [h₁,h₂]
  | congr h => simpa [residue] using congrArg List.length h
  | flip _ h => simp [mirror,h]
  | _ => simp [run,desc]

theorem pad_add (m a b : ℕ) : pad m (a+b) = pad m a ++ pad m b := by
  simp only [pad,run,Nat.mul_add,List.replicate_add]

private theorem vert_steps (m : ℕ) (i : ℤ) (n : ℕ) :
    Flow m (run i (2*m+1)) (run (i+n) (2*m+1)) := by
  induction n with
  | zero => simp only [Nat.cast_zero,add_zero]; exact .refl _
  | succ n h =>
    rw [Nat.cast_succ,← add_assoc]
    exact h.trans (.vert _)

theorem recolor (m : ℕ) (i j : ℤ) (a : ℕ) :
    Flow m (run i ((2*m+1)*a)) (run j ((2*m+1)*a)) := by
  have he : Flow m (run i (2*m+1)) (run j (2*m+1)) := by
    let q : ℤ := (2*m+1 : ℕ)
    have hp : 0 < q := by unfold q; omega
    refine (vert_steps m i ((j-i)%q).toNat).trans (.congr ?_)
    simp only [residue,run,List.map_replicate, Int.toNat_of_nonneg (Int.emod_nonneg (j-i) hp.ne')]
    congr 1
    change (i+(j-i)%q)%q = j%q
    rw [add_comm, Int.emod_add_emod, sub_add_cancel]
  induction a with
  | zero => simp only [Nat.mul_zero,run,List.replicate_zero]; exact .refl _
  | succ a h =>
    unfold run at *
    rw [Nat.mul_succ,List.replicate_add _ _ i,List.replicate_add _ _ j]
    exact h.append he

private theorem swap_letter (m a : ℕ) (i : ℤ) :
    Flow m (i :: pad m a) (pad m a ++ [i]) ∧ Flow m (pad m a ++ [i]) (i :: pad m a) := by
  have h := recolor m 0 i a
  have g := recolor m i 0 a
  have e : [i] ++ run i ((2*m+1)*a) = run i ((2*m+1)*a) ++ [i] := by
    simp only [run,List.singleton_append,← List.replicate_succ',List.replicate_succ]
  have hf := (Flow.refl [i]).append h
  have hg := h.append (.refl [i])
  rw [e] at hf
  rw [← e] at hg
  exact ⟨hf.trans (g.append (.refl _)),hg.trans ((Flow.refl _).append g)⟩

theorem swap_pad (m a : ℕ) (u : Word) :
    Flow m (u ++ pad m a) (pad m a ++ u) ∧ Flow m (pad m a ++ u) (u ++ pad m a) := by
  induction u with
  | nil => simp only [List.nil_append,List.append_nil]; exact ⟨.refl _,.refl _⟩
  | cons i u h =>
    obtain ⟨hl,hr⟩ := swap_letter m a i
    have hf := hl.append (.refl u)
    have hg := hr.append (.refl u)
    simp only [List.append_assoc,List.cons_append] at hf hg
    exact ⟨((Flow.refl [i]).append h.1).trans hf,hg.trans ((Flow.refl [i]).append h.2)⟩

theorem Stable.flow (h : Flow m u v) : Stable m u v :=
  ⟨0,0,h.append (.refl _)⟩

theorem Stable.trans (h : Stable m u v) (g : Stable m v w) : Stable m u w := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,g⟩ := g
  refine ⟨a+c,d+b,?_⟩
  have h₁ := h.append (.refl (pad m c))
  have h₂ := g.append (.refl (pad m b))
  simp only [List.append_assoc,← pad_add] at h₁ h₂
  rw [add_comm b c] at h₁
  exact h₁.trans h₂

theorem Stable.append_right (h : Stable m u v) (w : Word) : Stable m (u ++ w) (v ++ w) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a,b,?_⟩
  have g := h.append (.refl w)
  rw [List.append_assoc,List.append_assoc] at g ⊢
  exact ((Flow.refl u).append (swap_pad m a w).1).trans
    (g.trans ((Flow.refl v).append (swap_pad m b w).2))

theorem Stable.append (h : Stable m u v) (g : Stable m w x) :
    Stable m (u ++ w) (v ++ x) := by
  apply (h.append_right w).trans
  obtain ⟨a,b,g⟩ := g
  refine ⟨a,b,?_⟩
  simp only [List.append_assoc]
  exact (Flow.refl v).append g

theorem Stable.add (m : ℕ) (i : ℤ) : Stable m [] (run i (2*m+1)) := by
  refine ⟨1,0,?_⟩
  simpa [pad,run] using recolor m 0 i 1

theorem Stable.del (m : ℕ) (i : ℤ) : Stable m (run i (2*m+1)) [] := by
  refine ⟨0,1,?_⟩
  simpa [pad,run] using recolor m i 0 1

private theorem desc_merge (n k : ℕ) :
    desc 0 (n+k) = desc 0 n ++ desc (-(n:ℤ)) k := by
  simp only [desc,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [sub_eq_add_neg, add_comm]

private theorem desc_residue {n : ℕ} (h : 2*m+1 ∣ n) (k : ℕ) :
    residue m (desc (-(n:ℤ)) k) = residue m (desc 0 k) := by
  have hd : ((2*m+1:ℕ) : ℤ) ∣ -(n:ℤ) := dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h)
  simp only [desc,residue,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  rw [Int.sub_emod,Int.emod_eq_zero_of_dvd hd,Int.sub_emod 0 (a:ℤ),Int.zero_emod]

private theorem ramp_residue (m a : ℕ) :
    residue m (ramp m a ++ desc 0 (2*m+1)) = residue m (ramp m (a+1)) := by
  unfold ramp
  rw [Nat.mul_succ,desc_merge ((2*m+1)*a)]
  simp only [residue,List.map_append]
  congr 1
  exact (desc_residue (dvd_mul_right (2*m+1) a) (2*m+1)).symm

private theorem mirror_zero (n : ℕ) : mirror (run 0 n) = desc 0 n := by
  simp [mirror,run,List.mapIdx_replicate,desc]

private theorem mirror_mix (n : ℕ) :
    mirror (desc 0 n ++ run 0 n) = run 0 n ++ desc (-(n:ℤ)) n := by
  unfold mirror
  rw [List.mapIdx_append]
  congr 1
  · apply List.ext_getElem
    · simp [desc,run]
    · intro i hi hj
      simp [desc,run]
  · simp only [run,List.mapIdx_replicate,desc,List.length_map,List.length_range]
    apply List.map_congr_left
    intro a _
    simp [sub_eq_add_neg,add_comm]

private theorem mirror_flow (a : ℕ) :
    Flow m (pad m a ++ ramp m a) (mirror (ramp m a ++ pad m a)) := by
  unfold ramp pad
  rw [mirror_mix]
  exact (Flow.refl _).append (.congr (desc_residue (dvd_mul_right (2*m+1) a) _).symm)

/-- Convert as many complete blocks as desired, leaving the same buffer. -/
private theorem grow {a : ℕ} (h : Flow m (pad m (a+1)) (desc 0 (2*m+1) ++ pad m a))
    (b : ℕ) : Flow m (pad m (b+a)) (ramp m b ++ pad m a) := by
  induction b with
  | zero =>
    simp only [zero_add,ramp,mul_zero,desc,List.range_zero,List.map_nil,List.nil_append]
    exact .refl _
  | succ b ih =>
    have h₁ := ih.append (.refl (pad m 1))
    rw [← pad_add,List.append_assoc,← pad_add,show b+a+1 = b+1+a by omega] at h₁
    have h₂ := (Flow.refl (ramp m b)).append h
    rw [← List.append_assoc] at h₂
    exact h₁.trans (h₂.trans ((Flow.congr (ramp_residue m b)).append (.refl _)))

/-- Reflection of the same derivation absorbs all spare rows. -/
theorem Stable.realize (h : Stable m [] (desc 0 (2*m+1))) :
    ∃ H : ℕ, 0 < H ∧ 2*m+1 ∣ H ∧ Flow m (run 0 H) (desc 0 H) := by
  obtain ⟨a,b,h⟩ := h
  rw [List.nil_append] at h
  have e : a = b+1 := by
    have hl := h.length
    simp only [pad,run,desc,List.length_map,List.length_range,List.length_append,
      List.length_replicate] at hl
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*m+1 by omega)
    rw [Nat.mul_succ,add_comm _ (2*m+1),hl]
  subst a
  have h' := h.append (.refl (pad m 1))
  rw [← pad_add,List.append_assoc,← pad_add] at h'
  have g := grow h' (b+1)
  have gf := g.flip
  simp only [pad,mirror_zero] at gf
  refine ⟨(2*m+1)*(b+1+(b+1)), by positivity, dvd_mul_right .., ?_⟩
  exact g.trans (((swap_pad m (b+1) _).1).trans ((mirror_flow _).trans gf))

end Poly.TriWords
