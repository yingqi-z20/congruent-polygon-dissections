module

public import Poly.RotationSideEquations

@[expose] public section

/-! At least six hull sides lie on each outer side. With four copies the
two ends alone yield an impossible recurrence. With five, subtracting the
reflected equation first identifies the two hands up to translation. -/

noncomputable section
namespace Poly.Rotation.Views
open Set Hepta Complex
open scoped Classical

variable {n k : ℕ} {D : Dissection n k} {c a : ℂ} {w : ℝ} {i : Fin k} (V : Views D c w)

def owners (D : Dissection n k) (a : ℂ) := Finset.univ.filter (fun i => a ∈ D.part i)
def ends (D : Dissection n k) (a : ℂ) := owners D a ∪ owners D (a*root n)

def middle (a : ℂ) := V.along a \ ends D a

@[simp] theorem mem_owners : i ∈ owners D a ↔ a ∈ D.part i := by simp [owners]

@[simp] theorem mem_ends : i ∈ ends D a ↔ a ∈ D.part i ∨ a * root n ∈ D.part i := by
  simp [ends]

theorem owners_pair (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    ∃ i j, i ≠ j ∧ owners D a = {i,j} ∧ V.rev i = false ∧ V.rev j = true := by
  obtain ⟨i,j,hi,hj,hb,hb'⟩ := V.corner_owners hn hk ha
  refine ⟨i,j,by rintro rfl; simp [hb] at hb',?_,hb,hb'⟩
  ext l
  simp only [mem_owners,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hl
    cases h : V.rev l
    · exact .inl (V.corner_injective ha hl hi (h.trans hb.symm))
    exact .inr (V.corner_injective ha hl hj (h.trans hb'.symm))
  rintro (rfl | rfl)
  · exact hi
  exact hj

include V in
theorem owners_card (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    (owners D a).card = 2 := by
  obtain ⟨_,_,hne,he,_⟩ := V.owners_pair hn hk ha
  rw [he,Finset.card_pair hne]

include V in
theorem owners_disjoint (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    Disjoint (owners D a) (owners D (a * root n)) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  have hh := V.only_vertex (V.lt_one hk) ha (next_mem ha (by omega))
    (mem_owners.mp hi) (mem_owners.mp hj)
  exact adj_ne hn (crown_ne ha (by omega) one_ne_zero) true hh.symm

theorem ends_sub (hn : 5 ≤ n) (ha : a ∈ crown n 1) : ends D a ⊆ V.along a := by
  intro i hi
  rw [mem_along]
  rcases mem_ends.mp hi with h|h
  · exact (V.on_left hn ha h).1
  exact (V.on_right hn ha h).1


theorem along_card (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    (V.along a).card = (V.middle a).card + 4 := by
  have h₀ : (ends D a).card = 4 := by
    rw [ends,Finset.card_union_of_disjoint (V.owners_disjoint hn hk ha),
      V.owners_card hn hk ha,V.owners_card hn hk (next_mem ha (by omega))]
  rw [middle,← h₀,Finset.card_sdiff_add_card_eq_card (V.ends_sub hn ha)]

theorem middle_range (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : i ∈ V.middle a) :
    V.start a i ∈ Ioo 0 (1-w) := by
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
  have hs := V.mem_along.mp h
  have hh := V.start_range hn ha hs
  have hv (q) (hq : q ∈ crown n 1) : q ∈ block D c w i := by
    rw [V.aligned hs.1]
    exact V.tile_vertices _ hq
  constructor
  · apply hh.1.lt_of_ne
    intro he
    apply h'
    rw [mem_ends]
    left
    have ht := V.start_eq hn ha hs
    rw [← he,line_zero] at ht
    exact ht ▸ (show D.f i c+(w:ℂ)*a ∈ D.part i from hv _ ha)
  apply hh.2.lt_of_ne
  intro he
  apply h'
  rw [mem_ends]
  right
  have ht := V.side_point hn ha hs 1
  rw [he,mul_one,sub_add_cancel,line_one] at ht
  exact ht ▸ (show D.f i c+(w:ℂ)*(a*root n) ∈ D.part i from hv _ (next_mem ha (by omega)))

theorem split {M : Type*} [AddCommMonoid M] (hn : 5 ≤ n) (hk : 3 ≤ k)
    (ha : a ∈ crown n 1) (f : Bool → ℝ → M) :
    (∑ i ∈ V.along a, f (V.rev i) (V.start a i)) =
    f false 0 + f true 0 + (f false (1-w) + f true (1-w)) +
      ∑ i ∈ V.middle a, f (V.rev i) (V.start a i) := by
  have h₁ (g : Bool → M) {x} (hx : x ∈ crown n 1) :
      (∑ i ∈ owners D x, g (V.rev i)) = g false + g true := by
    obtain ⟨_,_,hne,he,hf,ht⟩ := V.owners_pair hn hk hx
    rw [he,Finset.sum_pair hne,hf,ht]
  rw [← Finset.sum_sdiff (V.ends_sub hn ha),add_comm,ends,
    Finset.sum_union (V.owners_disjoint hn hk ha)]
  congr 1
  apply congrArg₂ (· + ·)
  · rw [← h₁ (fun b => f b 0) ha]
    exact Finset.sum_congr rfl fun i hi => by rw [(V.on_left hn ha (mem_owners.mp hi)).2]
  rw [← h₁ (fun b => f b (1-w)) (next_mem ha (by omega))]
  exact Finset.sum_congr rfl fun i hi => by rw [(V.on_right hn ha (mem_owners.mp hi)).2]

private theorem middle_eq (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) (x : ℝ) :
    boundary (V.signal false) (V.signal true) (1-w) x +
    (∑ i ∈ V.middle a, V.signal (V.rev i) (x - V.start a i)) = target V.left V.right x := by
  have he := V.equation hn ha x
  rw [V.split hn hk ha (fun b t => V.signal b (x-t)),sub_zero] at he
  exact he

private theorem middle_flip (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) (x : ℝ) :
    boundary (V.signal false) (V.signal true) (1-w) x +
    (∑ i ∈ V.middle a, V.signal (!(V.rev i)) (x - (1-w-V.start a i))) =
    target V.left V.right x := by
  have he := V.reflected hn ha x
  rw [V.split hn hk ha (fun b t => V.signal (!b) (x-(1-w-t))),sub_zero,sub_self,sub_zero,
    Bool.not_false,Bool.not_true] at he
  rw [← he,boundary]
  abel

theorem middle_two (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    2 ≤ (V.middle a).card := by
  have he := V.middle_eq hn hk ha
  have he' := V.middle_flip hn hk ha
  have hh := V.separated hn hk
  have hs := V.signal_short hn (V.lt_one hk)
  by_contra! h
  have hc : (V.middle a).card = 0 ∨ (V.middle a).card = 1 := by omega
  rcases hc with h₀ | h₁
  · rw [Finset.card_eq_zero] at h₀
    exact hh.four (hs false) (hs true) (sub_pos.mpr (V.lt_one hk))
      (fun x => by simpa [h₀] using he x)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₁
  have hr := V.middle_range hn ha (i := i) (by simp [hi])
  simp only [hi,Finset.sum_singleton] at he he'
  cases hb : V.rev i
  · simp only [hb,Bool.not_false] at he he'
    exact hh.five (hs false) (hs true) hr.1 hr.2 he he'
  simp only [hb,Bool.not_true] at he he'
  have heq (x) : boundary (V.signal true) (V.signal false) (1-w) x =
      boundary (V.signal false) (V.signal true) (1-w) x := by unfold boundary; abel
  exact hh.five (hs true) (hs false) hr.1 hr.2 (fun x => by rw [heq,he])
    (fun x => by rw [heq,he'])

theorem six (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    6 ≤ (V.along a).card := by
  rw [V.along_card hn hk ha]
  have := V.middle_two hn hk ha
  omega

end Poly.Rotation.Views
