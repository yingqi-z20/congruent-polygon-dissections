module

public import Poly.OctRankSwap

@[expose] public section

/-! Two signed words are identified when they give the same wordValue in
every left and right context. This gives a monoid congruence. Positive
steps are units. A fixed change in score is central and has square one. -/

namespace Poly.HexStrip.Rows.Oct

def congruence (h : W → F) : Con (FreeMonoid Signed) where
  r p q := ∀ a b : P, act powers (a ++ p.toList ++ b) h = act powers (a ++ q.toList ++ b) h
  iseqv := ⟨fun _ _ _ => rfl, fun e a b => (e a b).symm,
    fun e d a b => (e a b).trans (d a b)⟩
  mul' := by
    intro p q s t e d a b
    simpa only [FreeMonoid.toList_mul, List.append_assoc] using
      (e a (s.toList ++ b)).trans (by simpa only [List.append_assoc] using d (a ++ q.toList) b)

abbrev WordQuot (h : W → F) := (congruence h).Quotient

def imageP (h : W → F) (p : P) : WordQuot h := (congruence h).mk' (FreeMonoid.ofList p)

@[simp] theorem imageP_nil (h : W → F) : imageP h [] = 1 := rfl

theorem imageP_append (h : W → F) (p q : P) :
    imageP h (p ++ q) = imageP h p * imageP h q := rfl

theorem imageP_surj (h : W → F) : Function.Surjective (imageP h) := by
  intro x
  obtain ⟨p, rfl⟩ := Con.mk'_surjective x
  exact ⟨p.toList, rfl⟩

def wordValue (h : W → F) : WordQuot h → F :=
  Quotient.lift (fun p : FreeMonoid Signed => act powers p.toList h)
    (fun p q e => by simpa using e [] [])

theorem wordValue_imageP (h : W → F) (p : P) :
    wordValue h (imageP h p) = act powers p h := rfl

def Shift {h : W → F} (p q : WordQuot h) (d : F) : Prop :=
  ∀ a b : WordQuot h, wordValue h (a*p*b) + wordValue h (a*q*b) = d

variable {h : W → F} {p q s : WordQuot h} {d : F}

theorem Shift.symm (e : Shift p q d) : Shift q p d :=
  fun a b => (add_comm ..).trans (e a b)

theorem Shift.left (e : Shift p q d) (x : WordQuot h) : Shift (x*p) (x*q) d := by
  intro a b
  simpa only [mul_assoc] using e (a*x) b

theorem Shift.right (e : Shift p q d) (x : WordQuot h) : Shift (p*x) (q*x) d := by
  intro a b
  simpa only [mul_assoc] using e a (x*b)

theorem Shift.same (e : Shift p q d) (t : Shift s q d) : p = s := by
  obtain ⟨p, rfl⟩ := imageP_surj h p
  obtain ⟨s, rfl⟩ := imageP_surj h s
  apply (congruence h).eq.mpr
  intro a b
  exact add_right_cancel ((e (imageP h a) (imageP h b)).trans
    (t (imageP h a) (imageP h b)).symm)

theorem Shift.eq (e : Shift p q 0) : p = q :=
  e.same (fun _ _ => CharTwo.add_self_eq_zero _)

private theorem context_eval (a x b : P) (h : W → F) :
    act powers (a ++ x ++ b) h =
      act powers a (fun u =>
        act powers b (fun v => act powers x (fun t => h (u ++ t ++ v)))) := by
  rw [List.append_assoc, act_append]
  congr 1
  funext u
  rw [act_append, act_comm]
  simp only [List.append_assoc]

theorem shift_of_context (h : W → F) (x y : P) (d : F)
    (he : ∀ u v : W, act powers x (fun t => h (u ++ t ++ v)) +
      act powers y (fun t => h (u ++ t ++ v)) = if u = [] ∧ v = [] then d else 0) :
    Shift (imageP h x) (imageP h y) d := by
  intro a b
  obtain ⟨a, rfl⟩ := imageP_surj h a
  obtain ⟨b, rfl⟩ := imageP_surj h b
  rw [← imageP_append, ← imageP_append, ← imageP_append, ← imageP_append,
    wordValue_imageP, wordValue_imageP, context_eval, context_eval, ← act_add]
  simp only [← act_add, he]
  rw [act_delta, act_delta]
  · simp
  · intro v hv
    simp [hv]
  · intro u hu
    exact act_zero _ _ _ (fun v => by simp [hu])

theorem opposite (hh : Bound 5 h) (i : Dir) (t : Bool) :
    imageP h [(i,t), (i,!t)] = imageP h [] := by
  apply Shift.eq
  apply shift_of_context
  intro u v
  have hz : h (u ++ i :: i :: i :: i :: i :: i :: v) = 0 := by
    apply hh
    simp only [List.length_append, List.length_cons]
    omega
  cases t <;> simp [act, powers, hz, CharTwo.add_eq_zero] <;> ring_nf <;>
    simp [CharTwo.two_eq_zero]

def generator (hh : Bound 5 h) (i : Dir) : (WordQuot h)ˣ :=
  ⟨imageP h [(i,false)], imageP h [(i,true)], opposite hh i false, opposite hh i true⟩

theorem generator_path (hh : Bound 5 h) (w : W) (i : Dir) (f r : Bool) :
    (↑(pathWord (generator hh) w i f r) : WordQuot h) = imageP h (path w i f r) := by
  let t := if r then w.reverse else w
  change (↑((t.map (stepWord (generator hh) i f)).prod) : WordQuot h) =
    imageP h (t.map (letter i f))
  clear_value t
  induction t with
  | nil => rfl
  | cons c t ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons,
      ← List.singleton_append, imageP_append]
    congr 1
    unfold stepWord letter
    dsimp only
    split <;> split <;> rename_i e <;> simp [e] <;> rfl

private theorem swapped_act (h : W → F) (i : Dir) (t : P) (u v : W) :
    act powers ([(i,false)] ++ t) (fun x => h (u ++ x ++ v)) +
      act powers (t ++ [(i,false)]) (fun x => h (u ++ x ++ v)) =
      act powers t (variation h i u v) := by
  rw [act_append, act_append]
  unfold variation
  simp [act, powers, act_add]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem ready_shift {a b : Bool} {θ : ℕ → F} {w : W} (hw : Ready a b θ w)
    (i : Dir) (f r : Bool) :
    let g := generator (testForm_bound a b θ)
    Shift (↑(g i * pathWord g w i f r) : WordQuot (testForm a b θ))
      (↑(pathWord g w i f r * g i) : WordQuot (testForm a b θ)) (residual a b θ i) := by
  dsimp only
  rw [Units.val_mul, Units.val_mul, generator_path]
  apply shift_of_context _ ([(i,false)] ++ path w i f r) (path w i f r ++ [(i,false)])
  intro u v
  rw [swapped_act, ready_variation hw]

end Poly.HexStrip.Rows.Oct
