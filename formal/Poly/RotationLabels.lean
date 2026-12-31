module

public import Poly.RotationOuter

@[expose] public section

/-! The two hands in a corner have complementary angular records. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex TriAxis Angular OrbitGroups
open scoped Real ComplexConjugate

variable {n k : ℕ} {D : Dissection n k} {c a : ℂ} {w : ℝ} {i j : Fin k}

theorem view_injective (hw : 0 < w) (c : ℂ) : Function.Injective (view c w) := by
  intro P Q he
  ext z
  have h (S) : (z-c)/(w:ℂ) ∈ view c w S ↔ z ∈ S := by
    change (c + (w:ℂ)*((z-c)/(w:ℂ)) ∈ S) ↔ _
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hw.ne'),add_sub_cancel]
  rw [← h P,he,h Q]

theorem hand_flip (s : Bool) (P : Set ℂ) : hand (!s) P = Hepta.flip (hand s P) := by
  cases s <;> simp [hand,Hepta.flip_flip]

theorem half_mirror {P : Set ℂ} (hn : 5 ≤ n) (hp : Region P) (hs : P ⊆ frame n 1)
    (t : ℝ) :
    half (Hepta.flip P) 1 (base n) t = -half P 1 (base n) (beta n-t) := by
  have hs' : Hepta.flip P ⊆ frame n 1 := (image_mono hs).trans (flip_frame n).subset
  have hp' : Region (Hepta.flip P) := hp.image conjLIE.toIsometryEquiv
  by_cases ht : t ∈ Icc 0 (beta n)
  · have h := beta_bounds hn
    rw [angle_at_zero hn hp'.closed hs' (by linarith [ht.1,h.1]) (by linarith [ht.2,h.2.2]),
      angle_at_zero hn hp.closed hs (by linarith [ht.2,h.1]) (by linarith [ht.1,h.2.2]),
      tip_flip,map_one,conj_ray]
  have he : beta n-t ∉ Icc 0 (beta n) := by
    intro h
    exact ht ⟨by linarith [h.2],by linarith [h.1]⟩
  rw [not_not.mp (mt (half_supported hn hp'.closed hs') ht),
    not_not.mp (mt (half_supported hn hp.closed hs) he),neg_zero]

namespace Views
variable (V : Views D c w)

theorem tile_hull : convexHull ℝ V.tile = frame n 1 := by
  obtain ⟨o,ho,he⟩ := V.ref
  rw [he,block,view_hull V.pos,(V.corner (show (1:ℂ) ∈ crown n 1 from rfl) ho).hull,
    view_frame V.pos]

theorem hand_sub (s : Bool) : hand s V.tile ⊆ frame n 1 := by
  have he : convexHull ℝ (hand s V.tile) = frame n 1 := by
    rw [hand_hull,V.tile_hull]
    cases s
    · rfl
    exact flip_frame _
  rw [← he]
  exact subset_convexHull _ _

theorem tile_vertices (s : Bool) : crown n 1 ⊆ hand s V.tile := by
  obtain ⟨o,ho,he⟩ := V.ref
  have h (q) (hq : q ∈ crown n 1) : q ∈ V.tile := by
    rw [he]
    exact (V.corner (show (1:ℂ) ∈ crown n 1 from rfl) ho).vertices q hq
  intro q hq
  cases s
  · exact h q hq
  exact ⟨_,h _ (conj_mem hq),conj_conj q⟩

theorem center_injective (hi : (V.angle i:ℂ) ∈ crown n 1)
    (hj : (V.angle j:ℂ) ∈ crown n 1) (hc : D.f i c = D.f j c) (hb : V.rev i = V.rev j) :
    i=j := by
  apply part_injective D
  apply view_injective V.pos (D.f i c)
  rw [← block,V.aligned hi,hc,← block,V.aligned hj,hb]

theorem side_injective (hn : 5 ≤ n) (ha : a ∈ crown n 1) (hi : V.OnSide a i)
    (hj : V.OnSide a j) (he : V.start a i = V.start a j) (hb : V.rev i = V.rev j) : i=j :=
  V.center_injective hi.1 hj.1 (add_right_cancel
    ((V.start_eq hn ha hi).trans (he.symm ▸ (V.start_eq hn ha hj).symm))) hb

theorem corner_injective (ha : a ∈ crown n 1) (hi : a ∈ D.part i) (hj : a ∈ D.part j)
    (hb : V.rev i = V.rev j) : i=j :=
  V.center_injective (V.on_of_corner ha hi) (V.on_of_corner ha hj)
    ((V.corner ha hi).center.trans (V.corner ha hj).center.symm) hb

theorem corner_owners (hn : 5 ≤ n) (hk : 3 ≤ k) (ha : a ∈ crown n 1) :
    ∃ i j, a ∈ D.part i ∧ a ∈ D.part j ∧ V.rev i = false ∧ V.rev j = true := by
  obtain ⟨i,j,hne,hi,hj,_⟩ := V.double hn hk a ha
  have h : V.rev i ≠ V.rev j := fun he => hne (V.corner_injective ha hi hj he)
  cases h₁ : V.rev i <;> cases h₂ : V.rev j
  · exact (h (h₁.trans h₂.symm)).elim
  · exact ⟨i,j,hi,hj,h₁,h₂⟩
  · exact ⟨j,i,hj,hi,h₂,h₁⟩
  exact (h (h₁.trans h₂.symm)).elim

def chart (s : Bool) := series (half (hand s V.tile) 1 (base n))

theorem coeff_chart (hn : 5 ≤ n) (s : Bool) (t : ℝ) :
    (V.chart s).coeff t = half (hand s V.tile) 1 (base n) t :=
  series_coeff (half_finite (hand_region _ V.tile_region) (base_ne hn) _) _

theorem chart_mirror (hn : 5 ≤ n) : V.chart true = -Y (beta n)*TriAxis.rev (V.chart false) := by
  apply series_ext
  intro t
  rw [neg_mul,AddMonoidAlgebra.coeff_neg,neg_apply,coeff_Y_mul,coeff_rev,neg_sub,
    V.coeff_chart hn,V.coeff_chart hn]
  change ((half (Hepta.flip V.tile) 1 (base n) t : ℤ) : ℝ) = _
  rw [half_mirror hn V.tile_region (V.hand_sub false),Int.cast_neg]
  rfl

theorem chart_mass (hn : 5 ≤ n) : mass (V.chart false) = 0 := by
  rw [chart,series_mass (half_finite (hand_region _ V.tile_region) (base_ne hn) _),
    half_total (hand_region _ V.tile_region) (base_ne hn),Int.cast_zero]

theorem corner_tips (hn : 5 ≤ n) (hk : 3 ≤ k) {d : ℂ} (hd : d ≠ 0) :
    tip (hand false V.tile) 1 d + tip (hand true V.tile) 1 d = tip (frame n 1) 1 d := by
  have h₁ : (1:ℂ) ∈ crown n 1 := rfl
  obtain ⟨i,j,hi,hj,hi',hj'⟩ := V.corner_owners hn hk h₁
  have hne : i ≠ j := by rintro rfl; simp [hi'] at hj'
  have ht (l) (hl : (1:ℂ) ∈ D.part l) :
      tip (block D c w l) ((1-D.f l c)/(w:ℂ)) d = tip (hand (V.rev l) V.tile) 1 d := by
    rw [V.aligned (V.on_of_corner h₁ hl),(V.corner h₁ hl).center,mul_one,sub_sub_cancel,
      div_self (ofReal_ne_zero.mpr V.pos.ne')]
  rw [← sum_tips D V.sides V.pos c _ hd,← Finset.sum_subset
    (Finset.subset_univ ({i,j} : Finset (Fin k))) ?_,Finset.sum_pair hne,ht i hi,ht j hj,hi',hj']
  intro l _ hl
  by_contra he
  have hm := tip_mem (view_region V.pos (D.region l) (D.f l c)).closed he
  change D.f l c + (w:ℂ)*((1-D.f l c)/(w:ℂ)) ∈ D.part l at hm
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr V.pos.ne'),add_sub_cancel] at hm
  cases hb : V.rev l
  · exact hl (Finset.mem_insert.mpr (.inl (V.corner_injective h₁ hm hi (hb.trans hi'.symm))))
  exact hl (Finset.mem_insert.mpr (.inr
    (Finset.mem_singleton.mpr (V.corner_injective h₁ hm hj (hb.trans hj'.symm)))))

theorem chart_add (hn : 5 ≤ n) (hk : 3 ≤ k) :
    V.chart false + V.chart true = Y (beta n) - 1 := by
  apply series_ext
  intro t
  have he : half (hand false V.tile) 1 (base n) t + half (hand true V.tile) 1 (base n) t =
      half (frame n 1) 1 (base n) t := by
    rw [half,half,half]
    split
    · exact V.corner_tips hn hk (ray_ne hn t)
    exact add_zero _
  rw [AddMonoidAlgebra.coeff_add,add_apply,V.coeff_chart hn,V.coeff_chart hn,
    ← Int.cast_add,he,half_frame hn,Int.cast_sub,← Y_zero,AddMonoidAlgebra.coeff_sub_apply,
    coeff_bit,coeff_bit]

abbrev Data := Packet (step n) (V.chart false) (V.chart true)
def left : V.Data := label (step n) (V.chart false) (V.chart true) (beta n)
def right : V.Data := label (step n) (V.chart false) (V.chart true) (step n)
def packet := pack (step n) (V.chart false) (V.chart true)

theorem separated (hn : 5 ≤ n) (hk : 3 ≤ k) : Separated V.left V.right :=
  Angular.separated (beta_bounds hn).1 (beta_bounds hn).2.1 (V.chart_add hn hk)
    (V.chart_mirror hn) (V.chart_mass hn)

end Views
end Poly.Rotation
