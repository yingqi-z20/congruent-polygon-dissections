module

public import Poly.SectorProfile

@[expose] public section

/-! Pick one source of the initial value at either end of a diameter.
Every remaining source will be treated separately. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {d j : ℕ} {S : Table} {F : Bool → ℝ → ℕ} {b c : Bool} {a r : RealActor}

theorem delay_other (w : ℝ) (b : Bool) (a : RealActor) :
    delay w (!b) a = w - delay w b a := by
  cases b <;> cases h : a.1 <;> simp [delay,h]

theorem delay_same (w : ℝ) (a : RealActor) : delay w (!a.1) a = a.2.1 := by
  cases h : a.1 <;> simp [delay,h]

theorem Profile.delay_nonneg (H : Profile S d F) (b : Bool) (ha : a ∈ S.state d j) :
    0 ≤ delay S.w b a := by
  have h := H.bound _ _ ha
  unfold delay
  split <;> linarith

theorem Profile.before (H : Profile S d F) {b : Bool} {z : ℝ}
    (hz : z < delay S.w b a) : cost S.w F b z a = 0 := H.neg _ _ (sub_neg.mpr hz)

theorem Profile.start (H : Profile S d F) (j : ℕ) (b : Bool) :
    ∃ a ∈ S.state d j, delay S.w b a = 0 ∧ F (a.1 ^^ b) 0 ≠ 0 := by
  obtain ⟨a,ha,h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((H.balance j b 0 le_rfl H.pos).trans_ne (by decide : 2 ≠ 0))
  have hd := (H.delay_nonneg b ha).eq_or_lt.resolve_right (fun h => h₀ (H.before h))
  rw [cost,← hd,sub_zero] at h₀
  exact ⟨a,ha,hd.symm,h₀⟩

theorem Profile.initial (H : Profile S d F) : ∃ b, F b 0 = 2 := by
  by_contra! he
  obtain ⟨i,hi⟩ := H.low
  have h (x : RealActor) (hx : x ∈ S.state d i) :
      cost S.w F false 0 x + cost S.w F true 0 x ≤ 1 := by
    have h' (b) (h : delay S.w b x = 0) : cost S.w F b 0 x ≤ 1 := by
      rw [cost,h,sub_zero]
      specialize he (x.1 ^^ b)
      have := H.small (x.1 ^^ b) 0
      omega
    rcases (H.delay_nonneg false hx).eq_or_lt with h₀ | h₀
    · have h₁ := delay_other S.w false x
      change delay S.w true x = _ at h₁
      rw [H.before (show 0 < delay S.w true x by linarith [H.pos]),add_zero]
      exact h' _ h₀.symm
    rw [H.before h₀,zero_add]
    rcases (H.delay_nonneg true hx).eq_or_lt with h₁ | h₁
    · exact h' _ h₁.symm
    · rw [H.before h₁]; decide
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,H.balance i false 0 le_rfl H.pos,H.balance i true 0 le_rfl H.pos] at hh
  simp at hh
  omega

def Full (S : Table) (F : Bool → ℝ → ℕ) (b : Bool) : Prop :=
  ∀ z, 0 ≤ z → z < S.w → F b z = 2

structure Ends (S : Table) (d j : ℕ) (F : Bool → ℝ → ℕ) where
  main : Bool → RealActor
  mem : ∀ b, main b ∈ S.state d j
  now : ∀ b, delay S.w b (main b) = 0
  active : ∀ b, F ((main b).1 ^^ b) 0 ≠ 0

def Profile.ends (H : Profile S d F) (j : ℕ) : Ends S d j F where
  main b := (H.start j b).choose
  mem b := (H.start j b).choose_spec.1
  now b := (H.start j b).choose_spec.2.1
  active b := (H.start j b).choose_spec.2.2

namespace Ends
variable (E : Ends S d j F)

def head (b : Bool) : Bool := (E.main b).1 ^^ b

def rest : Finset RealActor := ((S.state d j).erase (E.main false)).erase (E.main true)

theorem rest_mem (ha : a ∈ E.rest) : a ∈ S.state d j :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2

theorem ne (H : Profile S d F) : E.main false ≠ E.main true := by
  intro he
  have h := delay_other S.w false (E.main false)
  rw [E.now,sub_zero] at h
  rw [he] at h
  exact H.pos.ne ((E.now true).symm.trans h)

theorem rest_card (H : Profile S d F) :
    (S.state d j).card = E.rest.card + 2 := by
  have hm := Finset.mem_erase.mpr ⟨(E.ne H).symm,E.mem true⟩
  have hp := Finset.card_pos.mpr (show ((S.state d j).erase (E.main false)).Nonempty from
    ⟨_,hm⟩)
  rw [rest,Finset.card_erase_of_mem hm,Finset.card_erase_of_mem (E.mem false)]
  rw [Finset.card_erase_of_mem (E.mem false)] at hp
  omega

theorem eqn (H : Profile S d F) (b : Bool) {z : ℝ} (hz : 0 ≤ z) (hw : z < S.w) :
    F (E.head b) z + ∑ a ∈ E.rest, cost S.w F b z a = 2 := by
  have hh : delay S.w b (E.main (!b)) = S.w := by
    simpa only [Bool.not_not,E.now,sub_zero] using delay_other S.w (!b) (E.main (!b))
  have hz' : cost S.w F b z (E.main (!b)) = 0 := H.before (hh.symm ▸ hw)
  have he : cost S.w F b z (E.main b) = F (E.head b) z := by rw [cost,E.now,sub_zero]; rfl
  have hm := Finset.mem_erase.mpr ⟨(E.ne H).symm,E.mem true⟩
  have h := H.balance j b z hz hw
  rw [← Finset.add_sum_erase _ _ (E.mem false),← Finset.add_sum_erase _ _ hm] at h
  cases b <;> simp only [Bool.not_true,Bool.not_false] at hz' <;> rw [hz',he] at h <;>
    simpa only [rest,zero_add] using h

theorem empty_full (H : Profile S d F) (h : E.rest = ∅) (b : Bool) :
    Full S F (E.head b) := by
  intro z hz hw
  simpa [h] using E.eqn H b hz hw

theorem cases_mem (ha : a ∈ S.state d j) :
    a = E.main false ∨ a = E.main true ∨ a ∈ E.rest := by
  by_cases h : a = E.main false
  · exact Or.inl h
  by_cases h' : a = E.main true
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h',Finset.mem_erase.mpr ⟨h,ha⟩⟩))

theorem conflict (H : Profile S d F) {b : Bool} {z : ℝ} (hz : 0 ≤ z) (hw : z < S.w)
    (ha : a ∈ E.rest) (ho : F (E.head b) z = 2) : cost S.w F b z a = 0 := by
  have h := E.eqn H b hz hw
  have := Finset.single_le_sum (f := cost S.w F b z) (fun _ _ => Nat.zero_le _) ha
  omega

end Ends

theorem Profile.unique (H : Profile S d F) {b : Bool} {z : ℝ} (hz : 0 ≤ z) (hw : z < S.w)
    {x y : RealActor} (hx : x ∈ S.state d j) (hy : y ∈ S.state d j)
    (h₁ : cost S.w F b z x = 2) (h₂ : cost S.w F b z y ≠ 0) : x = y := by
  by_contra he
  have h := H.balance j b z hz hw
  rw [← Finset.add_sum_erase _ _ hx] at h
  have := Finset.single_le_sum (f := cost S.w F b z) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨Ne.symm he,hy⟩)
  omega

end Poly.Lift.Restrict
