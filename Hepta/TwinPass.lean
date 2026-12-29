module
public import Hepta.TwinNames
public import Hepta.CheckedTwin

@[expose] public section
namespace Hepta.RotBound

theorem lookup {a b c : ℕ} (ha : a<84) (hd : 12 ∣ a) (hb : b<84) (hc : c<84) :
    check a b c = true := by
  obtain ⟨i,rfl⟩ := hd
  have he : batch i = true := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact test0
    · exact test1
    · exact test2
    · exact test3
    · exact test4
    · exact test5
    · exact test6
  exact List.all_eq_true.mp (List.all_eq_true.mp he _ (List.mem_range.mpr hb)) _
    (List.mem_range.mpr hc)

theorem run {w : Code} {f : Bool} (hw : w.a<84 ∧ w.b<84 ∧ w.c<84)
    (hr : 12 ∣ w.a ∨ (f = false ∧ 12 ∣ w.c)) : w.pass f = true := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨ha,hb,hc⟩ := hw
  rcases hr with hd|⟨rfl,hd⟩
  · have h := lookup ha hd hb hc
    simp only [check,Bool.and_eq_true] at h
    cases f
    · exact h.1.1
    exact h.1.2
  have h := lookup hc hd ha hb
  simp only [check,Bool.and_eq_true] at h
  exact h.2

def flag (w : Code) (f : Bool) (d i : ℕ) := (d%i == 0) && w.atK f (d/i)

theorem masks {w : Code} {f : Bool} {d : ℕ} (h : w.test f d = true) :
    ∃ l j : ℕ, (l=21 ∨ l=28 ∨ l=42) ∧ (j=3 ∨ j=6) ∧
    ∀ i, (i=3 ∨ i=4 ∨ i=6 ∨ i=21 ∨ i=28 ∨ i=42) →
        flag w f d i = true → i=l ∨ i=j := by
  let z := flag w f d
  have hh : (! z 4 && !(z 3 && z 6) &&
      (if z 42 then !(z 21) && !(z 28) else !(z 21 && z 28))) = true := by
    unfold Code.test at h
    split at h
    · contradiction
    exact h
  refine ⟨if z 42 then 42 else if z 21 then 21 else 28,if z 3 then 3 else 6,?_,?_,?_⟩
  · split
    · exact .inr (.inr rfl)
    split
    · exact .inl rfl
    exact .inr (.inl rfl)
  · split <;> simp
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hh
  change ∀ i, _ → z i = true → _
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) hz
  · exact .inr (by simp [hz])
  · simp [hz] at hh
  · right
    have hn := hh.1.2
    simp [hz] at hn
    simp [hn]
  · left
    cases hv : z 42
    · simp [hz]
    simp [hv,hz] at hh
  · left
    cases hv : z 42
    · cases hl : z 21
      · rfl
      simp [hv,hl,hz] at hh
    simp [hv,hz] at hh
  · exact .inl (by simp [hz])

end Hepta.RotBound
