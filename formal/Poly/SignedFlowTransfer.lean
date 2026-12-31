module

public import Poly.SignedFlowCurrent

@[expose] public section

/-! Finite-to-one transfer to auxiliary vertices. Contributions are
added before the fibers are merged, so injectivity is unnecessary. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex
open scoped Classical

variable {n p q A k L : ℕ} {K : Set ℂ} {u : Node p q} {D E : Finset ℂ}
variable {a b : ℂ → Node p q} {f g : Fn}

def carry (D : Finset ℂ) (a : ℂ → Node p q) : Fn →+ Charge p q where
  toFun f c z := ∑ d ∈ D, if a (z-d) = (d,c) then f (z-d) else 0
  map_zero' := by ext; simp
  map_add' := by
    intro f g
    funext c z
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split <;> simp

theorem carry_apply (D : Finset ℂ) (a : ℂ → Node p q) (f : Fn) (c : Layer p q) (z : ℂ) :
    carry D a f c z = ∑ d ∈ D, if a (z-d) = (d,c) then f (z-d) else 0 := rfl

theorem carry_const (hd : u.1 ∈ D) (ha : ∀ x ∈ K, a x = u) :
    carry D a (chi K) = place K u := by
  funext c z
  rw [carry_apply,Finset.sum_eq_single_of_mem _ hd]
  · by_cases hz : z-u.1 ∈ K
    · rw [ha _ hz]
      simp [place,chi,hz,Prod.ext_iff,eq_comm]
    · simp [chi,hz,place]
  · intro d _ he
    by_cases hz : z-d ∈ K
    · rw [ha _ hz]
      exact ite_eq_right (fun h => he (congrArg Prod.fst h).symm)
    · simp [chi,hz]

def translate (d : ℂ) (f : Fn) : Fn := fun z => f (z-d)

def nextAt (b : ℂ → Node p q) (d : ℂ) (x : ℂ) : Node p q :=
  (d+(b (x+d)).1,(b (x+d)).2)

theorem carry_shift (D : Finset ℂ) (a : ℂ → Node p q) (d : ℂ) (f : Fn) :
    carry D a (translate d f) = carry (D.image (d+·)) (nextAt a d) f := by
  funext c z
  rw [carry_apply,carry_apply,Finset.sum_image (by
    intro x _ y _ h
    exact add_left_cancel h)]
  apply Finset.sum_congr rfl
  intro y _
  simp only [translate,nextAt,show z-(d+y)+d = z-y by ring,show z-y-d=z-(d+y) by ring,
    add_right_inj,Prod.ext_iff]

theorem off_shift {P : ℂ → Prop} (h : Off P) (d : ℂ) : Off (fun z => P (z-d)) := by
  obtain ⟨L,hL,h⟩ := h
  let sl (l : Line) : Line := ⟨l.p+d,l.d,l.ne⟩
  refine ⟨sl '' L,hL.image _,fun z hz => h (z-d) ?_⟩
  intro l hl
  simpa only [sl,show z-d-l.p=z-(l.p+d) by ring] using hz (sl l) (mem_image_of_mem sl hl)

theorem carry_off (D : Finset ℂ) (a : ℂ → Node p q) (h : Off (fun z => f z = g z)) :
    Off (fun z => ∀ c, carry D a f c z = carry D a g c z) := by
  apply (Off.all (fun d : D => off_shift h d.val)).mono
  intro z hz c
  rw [carry_apply,carry_apply]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hz ⟨d,hd⟩]

private def mask (K : Set ℂ) (F C : Finset Test) := K ∩ {x | code F x = C}

private theorem split_mask (K : Set ℂ) (F : Finset Test) :
    chi K = ∑ C ∈ cells F univ, chi (mask K F C) := by
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (code F x) (mem_cells.mpr ⟨x,mem_univ _,rfl⟩)]
  · simp [chi,mask]
  · intro C _ hc
    simp [chi,mask,Ne.symm hc]

variable [NeZero p] [NeZero q] {G : Graph n p q}

open Graph

/-- The input mask and both endpoint labels need only be determined by
the same A affine tests as the relevant legality bits. -/
theorem send_mask (hc : Cost A (fun x => (x ∈ K,a x,b x,G.view (k+L) x)))
    (h : ∀ x ∈ K, (a x).1 ∈ D ∧ (b x).1 ∈ E ∧ (a x).1 ∈ G.disk k ∧
      ∃ l ≤ L, G.Walk {x} l (a x) (b x)) :
    Sends G A ((A+1)^2*L) (carry D a (chi K) - carry E b (chi K)) := by
  obtain ⟨F,hF,he⟩ := hc
  rw [split_mask K F,map_sum,map_sum,← Finset.sum_sub_distrib]
  have hn : (cells F univ).card ≤ (A+1)^2 :=
    (cell_count F).trans (Nat.pow_le_pow_left (by omega) _)
  apply Sends.mono _ le_rfl (Nat.mul_le_mul_right L hn)
  apply Sends.sum
  intro C hC
  obtain ⟨x,_,ex⟩ := mem_cells.mp hC
  have hj (y : ℂ) (ey : code F y = C) := he x y (ex.trans ey.symm)
  simp only [Prod.mk.injEq] at hj
  by_cases hx : x ∈ K
  · have hK : mask K F C = {y | code F y = C} := by
      ext y
      exact ⟨fun h => h.2,fun hy => ⟨(hj y hy).1 ▸ hx,hy⟩⟩
    obtain ⟨hu,hv,hd,l,hl,hw⟩ := h x hx
    rw [carry_const (K := mask K F C) (a := a) hu (fun y hy => (hj y hy.2).2.1.symm),
      carry_const (K := mask K F C) (a := b) hv (fun y hy => (hj y hy.2).2.2.1.symm),hK]
    have hw' := hw.lift (K := {y | code F y = C}) hd (Nat.add_le_add_left hl k)
      (fun y hy => (hj y hy).2.2.2)
    exact (hw'.sends (patch_cell hF _)).mono le_rfl hl
  · have h0 : chi (mask K F C) = 0 := by
      funext y
      exact ite_eq_right (fun hy : y ∈ mask K F C => hx ((hj y hy.2).1.symm ▸ hy.1))
    rw [h0,map_zero,map_zero,sub_self]
    exact Sends.zero.mono le_rfl (Nat.zero_le _)

namespace Graph

variable {M : ℝ} {R j : ℕ} (H : G.Folding M k R)

include H in
theorem Folding.between (x : ℂ) (u v : Node p q)
    (hu : x+u.1 ∈ G.area u.2) (hv : x+v.1 ∈ G.area v.2)
    (hd : v.1-u.1 ∈ G.disk j) :
    ∃ l ≤ (j+2)*R, G.Walk {x} l u v := by
  let U := (x+u.1,u.2)
  let V := (x+v.1,v.2)
  have hd' : V.1-U.1 ∈ G.disk j := by simpa [U,V] using hd
  obtain ⟨l,hl,hw⟩ := H.connect (u := U) (v := V) hu hv hd'
  exact ⟨l,hl,by simpa [relative,U,V] using hw.relative x⟩

end Graph

end Poly.Signed.Flow
