module

public import Rounding.CutPath

@[expose] public section

/-! A code for a separated pair of coordinates consists of one crossing
edge, the time along the grid walk, a bounded error relative to the
edge source, and the total displacement. Count codes, then restore the
multiplicities of both endpoint fibres. -/

noncomputable section
namespace Rounding.Graph.Cut
open scoped Classical

variable {d L B : ℕ} {V E : Type} {G : Graph V E}
variable {π : V → Grid d} {q : Finset V} {a : Finset E} {U : Set V}

private def decode (G : Graph V E) (π : V → Grid d)
    (c : E × ℕ × Grid d × Grid d) : Grid d × Grid d :=
  let x := π (G.src c.1) - c.2.2.1 - progress c.2.2.2 c.2.1
  (x,x+c.2.2.2)

private theorem read_code (G : Graph V E) (π : V → Grid d) (x y : Grid d)
    (e : E) (i : ℕ) :
    decode G π (e,i,π (G.src e)-point x y i,y-x) = (x,y) := by
  simp only [decode,point,sub_sub_cancel,add_sub_cancel_right,add_sub_cancel]

theorem count_coords
    (hbox : q.image π = box (0 : Grid d) L)
    (hlift : ∀ x ∈ q, ∀ y ∈ q, π y ∈ box (π x) 1 →
      x ∈ U → y ∉ U → ∃ e ∈ a, G.Cross U e ∧ π (G.src e) ∈ box (π x) (B^2)) :
    ((q.filter (· ∈ U)).image π).card * ((q.filter (· ∉ U)).image π).card ≤
      (a.filter (G.Cross U)).card * ((2*L+1) * ((2*B^2+1)^d * (2*(2*L)+1)^d)) := by
  let codes := a.filter (G.Cross U) ×ˢ
    (Finset.range (2*L+1) ×ˢ (box (0 : Grid d) (B^2) ×ˢ box (0 : Grid d) (2*L)))
  have sub : ((q.filter (· ∈ U)).image π ×ˢ (q.filter (· ∉ U)).image π) ⊆
      codes.image (decode G π) := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hX,hY⟩ := Finset.mem_product.mp h
    change X ∈ _ at hX
    change Y ∈ _ at hY
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨hx,hu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hv⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,hi,e,he,hc,hs⟩ := hit hbox hlift hx hy hu hv
    have hδ : π (G.src e)-point (π x) (π y) i ∈ box (0 : Grid d) (B^2) := by
      simpa only [mem_box,Pi.sub_apply,Pi.zero_apply,sub_zero] using hs
    have hv' := displacement (L := L) (hbox ▸ Finset.mem_image_of_mem π hx)
      (hbox ▸ Finset.mem_image_of_mem π hy)
    refine Finset.mem_image.mpr ⟨_,?_,read_code G π (π x) (π y) e i⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨he,hc⟩,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
        Finset.mem_product.mpr ⟨hδ,hv'⟩⟩⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [codes,Finset.card_product,Finset.card_range,card_box] using h

theorem fibre_bound
    (hfib : ∀ z : Grid d, (q.filter (fun x => π x = z)).card ≤ B)
    {u : Finset V} (hu : u ⊆ q) :
    u.card ≤ (u.image π).card * B := by
  have h (z : Grid d) (_ : z ∈ u.image π) : (u.filter (fun x => π x = z)).card ≤ B := by
    refine (Finset.card_le_card ?_).trans (hfib z)
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hu hx,he⟩
  simpa only [← Finset.card_eq_sum_card_image,smul_eq_mul] using
    Finset.sum_le_card_nsmul _ _ _ h

theorem count_pairs
    (hbox : q.image π = box (0 : Grid d) L)
    (hfib : ∀ z : Grid d, (q.filter (fun x => π x = z)).card ≤ B)
    (hlift : ∀ x ∈ q, ∀ y ∈ q, π y ∈ box (π x) 1 →
      x ∈ U → y ∉ U → ∃ e ∈ a, G.Cross U e ∧ π (G.src e) ∈ box (π x) (B^2)) :
    (q.filter (· ∈ U)).card * (q.filter (· ∉ U)).card ≤
      B^2 * ((a.filter (G.Cross U)).card * ((2*L+1) * ((2*B^2+1)^d * (2*(2*L)+1)^d))) := by
  have h := Nat.mul_le_mul
    (fibre_bound hfib (Finset.filter_subset (· ∈ U) q))
    (fibre_bound hfib (Finset.filter_subset (· ∉ U) q))
  apply h.trans
  rw [mul_mul_mul_comm,mul_comm _ (B*B),← sq]
  exact Nat.mul_le_mul_left _ (count_coords hbox hlift)

end Rounding.Graph.Cut
