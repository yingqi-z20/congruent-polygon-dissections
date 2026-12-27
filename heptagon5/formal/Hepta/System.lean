module
public import Hepta.Weights
public import Hepta.Direct

@[expose] public section
noncomputable section
namespace Hepta.Gr
open Function Finset

def part (g : Fin 5 → Placement) (b : Bool) := univ.filter (fun i => (g i).rev = b)

@[simp] theorem mem_part {g : Fin 5 → Placement} {b} {i} :
    i ∈ part g b ↔ (g i).rev = b := by simp [part]

@[simp] theorem compl_part (g : Fin 5 → Placement) :
    (part g false)ᶜ = part g true := by ext; simp

theorem split_sum {M : Type*} [AddCommMonoid M] (g : Fin 5 → Placement) (f : Fin 5 → M) :
    ∑ i, f i = (∑ i ∈ part g false, f i) + ∑ i ∈ part g true, f i := by
  rw [← sum_add_sum_compl (part g false), compl_part]

def rows (g : Fin 5 → Placement) (f : View → ℂ) (v : View) :=
  ∑ i, f ((g i).perm v)

abbrev layer (b : Bool) (f : View → ℂ) (y : Circle) := f (b,y)

def block (g : Fin 5 → Placement) (τ : Weight) (b : Bool) :=
  ∑ i ∈ part g b, τ (g i).u

def det (g : Fin 5 → Placement) (τ : Weight) := N (block g τ false) - N (block g τ true)

def constantGrades (g : Fin 5 → Placement) (d : Rate) :=
  ∀ i j, (g i).rev = (g j).rev → d (g i).u = d (g j).u

variable {L : Layout 7} {g : Fin 5 → Placement} {τ : Weight}
    {f : View → ℂ} {c : Circle → ℂ} {d : Rate}

theorem det_seven (hg : L.realizes g) (hp : ∀ y, Pulse (τ y))
    (ha : ∀ y, At (τ y) (d y)) (hne : ¬constantGrades g d) (h : det g τ = 0) :
    det g (τ^7) = 0 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := L.both_signs hg
  have hs : (part g false).Nonempty := ⟨i,mem_part.mpr hi⟩
  have ht : (part g true).Nonempty := ⟨j,mem_part.mpr hj⟩
  have he : ¬(Uniform (fun k => d (g k).u) (part g false) ∧
      Uniform (fun k => d (g k).u) (part g true)) := by
    rintro ⟨h₁,h₂⟩
    apply hne
    intro a b h
    cases h' : (g b).rev
    · exact h₁ a (mem_part.mpr (h.trans h')) b (mem_part.mpr h')
    · exact h₂ a (mem_part.mpr (h.trans h')) b (mem_part.mpr h')
  unfold det block at h ⊢
  simp only [MonoidHom.pow_apply]
  exact sub_eq_zero.mpr (lift_det (compl_part _) hs ht (fun i => hp (g i).u)
    (fun i => ha (g i).u) he (sub_eq_zero.mp h))

theorem finite_layer (hf : HasFiniteSupport f) (b) : HasFiniteSupport (layer b f) :=
  HasFiniteSupport.comp_of_injective (f := f) (g := fun y => (b,y))
    (fun _ _ e => congrArg Prod.snd e) hf

theorem row_eq (τ : Weight) (hf : HasFiniteSupport f) (he : ∀ v, rows g f v = c v.2)
    (b : Bool) :
    ∑ i, T τ (layer b (f ∘ (g i).perm)) = T τ c := by
  have hh (i) : HasFiniteSupport (layer b (f ∘ (g i).perm)) :=
    finite_layer (hf.comp_of_injective (g i).perm.injective) _
  rw [← T_sum τ hh]
  exact congrArg (T τ) (funext fun y => he (b,y))

theorem first_row (hp : ∀ y, Pulse (τ y)) (hf : HasFiniteSupport f)
    (he : ∀ v, rows g f v = c v.2) :
    dagger (block g τ false)*T τ (layer false f) +
    dagger (block g τ true)*T τ (layer true f) = T τ c := by
  rw [← row_eq τ hf he false,split_sum g]
  have h (b) (i) (hi : i ∈ part g b) :
      dagger (τ (g i).u)*T τ (layer b f) = T τ (layer false (f ∘ (g i).perm)) := by
    rw [dagger_of_pulse hp,← T_shift]
    apply congrArg (T τ)
    ext y
    simp [layer,Placement.perm,follow,Equiv.prodShear,mem_part.mp hi]
    cases b <;> simp
  simp only [block,map_sum,sum_mul]
  exact congrArg₂ (·+·) (sum_congr rfl (h false)) (sum_congr rfl (h true))

theorem second_row (τ : Weight) (hf : HasFiniteSupport f) (he : ∀ v, rows g f v = c v.2) :
    block g τ false*T τ (layer true f) +
    block g τ true*T τ (layer false f) = T τ c := by
  rw [← row_eq τ hf he true,split_sum g]
  have h (b) (i) (hi : i ∈ part g b) :
      τ (g i).u * T τ (layer (!b) f) = T τ (layer true (f ∘ (g i).perm)) := by
    have hh := T_shift τ (g i).u⁻¹ (layer (!b) f)
    rw [inv_inv] at hh
    rw [← hh]
    apply congrArg (T τ)
    ext y
    cases b <;> simp [layer,Placement.perm,follow,Equiv.prodShear,mem_part.mp hi]
  simp only [block,sum_mul]
  exact congrArg₂ (·+·) (sum_congr rfl (h false)) (sum_congr rfl (h true))

theorem eliminate (hp : ∀ y, Pulse (τ y)) (hf : HasFiniteSupport f)
    (he : ∀ v, rows g f v = c v.2) :
    det g τ * T τ (layer false f) = (block g τ false - dagger (block g τ true)) * T τ c := by
  unfold det N
  linear_combination block g τ false * first_row hp hf he -
    dagger (block g τ true) * second_row τ hf he

theorem singular (hp : ∀ y, Pulse (τ y)) (hf : HasFiniteSupport f)
    (he : ∀ v, rows g f v = 0) (b : Bool) (hn : T τ (layer b f) ≠ 0) : det g τ = 0 := by
  apply (mul_eq_zero.mp _).resolve_right hn
  cases b
  · simpa using eliminate (c := 0) hp hf he
  · have h₁ := first_row (c := 0) hp hf he
    have h₂ := second_row (c := 0) τ hf he
    rw [T_zero] at h₁ h₂
    unfold det N
    linear_combination dagger (block g τ false) * h₂ - block g τ true * h₁

theorem detect_kernel (d : Rate) (hf : HasFiniteSupport f) (hn : f ≠ 0)
    (he : ∀ v, rows g f v = 0) : ∃ k,
    det g (wave d k) = 0 ∧ ((∀ b y, f (b,-y) = -f (b,y)) → wave d k (-1) = -1) := by
  obtain ⟨⟨b,y⟩,hy⟩ := Function.ne_iff.mp hn
  obtain ⟨k,hk⟩ := T_detect d (finite_layer hf b) (fun e => hy (congrFun e y))
  exact ⟨k,singular (wave_pulse d k) hf he b hk,fun h => T_odd _ (h b) hk⟩

end Hepta.Gr
